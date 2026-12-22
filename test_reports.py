"""Controlled double approvals with independent disposable keys. No Gyre worker misbehavior."""
import datetime as dt
import subprocess, tempfile, sys
from pathlib import Path
import os
from itertools import product
from cryptography import x509
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA87PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding
from audit import audit, approvals, commitment, context, require

def must_reject(f,*args):
    try:
        f(*args)
    except (ValueError,InvalidSignature):
        return
    raise RuntimeError('unexpected acceptance')

def flip(b,n):
    return b[:n]+bytes([b[n]^1])+b[n+1:]

def main(d):
    d.mkdir(exist_ok=False)
    ca = MLDSA65PrivateKey.generate()
    pk = ca.public_key().public_bytes_raw()
    keys = [MLDSA87PrivateKey.generate() for _ in range(4)]
    raw = b''.join(k.public_key().public_bytes_raw() for k in keys)
    (d/'members').write_bytes(raw)
    (d/'issuer.raw').write_bytes(pk)
    slot = 1
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME,'Synthetic test')])
    start = dt.datetime(2026,1,1,tzinfo=dt.timezone.utc)
    builder = (x509.CertificateBuilder().subject_name(name).issuer_name(name)
               .public_key(ca.public_key()).not_valid_before(start)
               .not_valid_after(start+dt.timedelta(days=365)))
    msgs,receipts = {},{}
    for label,serial in [('A',11),('B',12),('C',11)]:
        cert = builder.serial_number(serial).sign(ca,None)
        msg = msgs[label] = cert.tbs_certificate_bytes
        receipts[label] = [k.sign(commitment(pk,slot,msg),context(pk,slot)) for k in keys]
        for omit in range(4):
            votes = b''.join(bytes([i])+s for i,s in enumerate(receipts[label]) if i!=omit)
            approvals(raw,pk,slot,msg,votes)
            base = d/f'{label}{omit}'
            for ext,data in [('tbs',msg),('sig',cert.signature),('der',cert.public_bytes(Encoding.DER)),('votes',votes)]:
                base.with_suffix('.'+ext).write_bytes(data)
    require(msgs['A']==msgs['C'] and (d/'A0.sig').read_bytes()!=(d/'C0.sig').read_bytes(),'retry generation')
    for a,b in product(range(4),repeat=2):
        i,j = [x for x in range(4) if x not in (a,b)][:2]
        report = (bytes([i,j])+commitment(pk,slot,msgs['A'])+commitment(pk,slot,msgs['B'])+
                  b''.join(receipts[label][n] for n in (i,j) for label in ('A','B')))
        require(audit(raw,pk,slot,report)==(i,j),'intersection')
        (d/f'expected{a}{b}').write_bytes(report)
    print('Python verified 16 quorum pairs and 12 approval sets',flush=True)
    for n in [0,1,2,66,130,4757,9384,14011,18637]:
        must_reject(audit,raw,pk,slot,flip(report,n))
    for bad in [report[:-1],report+b'0',report[:1]*2+report[2:],report[:66]+report[2:66]+report[130:]]:
        must_reject(audit,raw,pk,slot,bad)
    must_reject(audit,raw,pk,2,report)
    must_reject(audit,raw,flip(pk,0),slot,report)
    must_reject(audit,raw[:2592]*4,pk,slot,report)
    print('Python rejected 16 report mutations or wrong inputs',flush=True)
    cmd=[os.environ.get('GYRE_JURY', '.lake/build/bin/jury'),d/'members',d/'issuer.raw','1']
    def run(*args,negative=False):
        result=subprocess.run([*cmd,*args],capture_output=True,text=True,timeout=120)
        if negative:
            require(result.returncode!=0 and ('invalid evidence' in result.stderr or 'rejected ' in result.stderr),
                    result.stderr or result.stdout)
        else:
            require(result.returncode==0,result.stderr or result.stdout)
    for a,b in product(range(4),repeat=2):
        wire=d/f'actual{a}{b}'
        run('compare',d/f'A{a}',d/f'B{b}',wire)
        require(wire.read_bytes()==(d/f'expected{a}{b}').read_bytes(),'wrong pair')
        audit(raw,pk,slot,wire.read_bytes())
    print('Native Lean and Python produced identical reports for all 16 pairs',flush=True)
    run('compare',d/'A3',d/'B2',d/'report.bin')
    proof=(d/'report.bin').read_bytes()
    require(proof==(d/'expected32').read_bytes(),'wire mismatch')
    require(audit(raw,pk,slot,proof)==(0,1),'external audit')
    run('audit',d/'report.bin')
    run('compare',d/'A3',d/'C2',d/'no-report')
    require(not (d/'no-report').exists(),'retry misclassified')
    (d/'changed').write_bytes(flip(proof,14011))
    run('audit',d/'changed',negative=True)
    file=d/'A0.votes'
    valid=file.read_bytes()
    for broken in [flip(valid,1),valid[:-1],valid+b'0',valid[:4628]*3,valid[4628:9256]+valid[:4628]+valid[9256:]]:
        file.write_bytes(broken)
        run('check',d/'A0',negative=True)
    file.write_bytes(valid)
    for slot_input in ['0','2']:
        cmd[-1]=slot_input
        run('audit',d/'report.bin',negative=True)
    cmd[-1]='1'
    print('Lean conflict, replay, mutation, and independent wire comparison passed')

if __name__=='__main__':
    if len(sys.argv)==2: main(Path(sys.argv[1]))
    else:
        with tempfile.TemporaryDirectory(dir='.') as t: main(Path(t)/'test')
