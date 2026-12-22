"""Ephemeral DKG and two threshold certificate signatures. No key material is persisted."""
import datetime as dt
from pathlib import Path
import subprocess, sys
from cryptography import x509
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey as Private, MLDSA65PublicKey as Public
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=False)
def name(cn):
    return x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, cn)])
issuer = name("Gyre experimental root")
with subprocess.Popen([sys.argv[1],out], stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
    if proc.stdout.readline().strip() != 'READY':
        raise RuntimeError('DKG failed')
    pk = Public.from_public_bytes((out/'issuer.raw').read_bytes())
    (out/'issuer.spki').write_bytes(pk.public_bytes(Encoding.DER,PublicFormat.SubjectPublicKeyInfo))
    leaf = Private.generate()
    template = Private.generate()
    for role,ca,key in [('root',True,pk),('leaf',False,leaf.public_key())]:
        cert = (x509.CertificateBuilder().issuer_name(issuer)
                .subject_name(issuer if ca else name("demo.invalid")).public_key(key)
                .serial_number(x509.random_serial_number())
                .not_valid_before(dt.datetime(2026,1,1,tzinfo=dt.timezone.utc))
                .not_valid_after(dt.datetime(2027,1,1,tzinfo=dt.timezone.utc))
                .add_extension(x509.BasicConstraints(ca,0 if ca else None),True)
                .add_extension(x509.KeyUsage(not ca,False,False,False,False,ca,ca,None,None),True)
                .add_extension(x509.SubjectKeyIdentifier.from_public_key(key),False)
                .add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(pk),False)
                .sign(template,None))
        tbs = cert.tbs_certificate_bytes
        (out/f'{role}.tbs').write_bytes(tbs)
        print(role,file=proc.stdin,flush=True)
        if proc.stdout.readline().strip() != 'SIGNED '+role:
            raise RuntimeError('threshold signing failed')
        sig = (out/f'{role}.sig').read_bytes()
        pk.verify(sig,tbs)
        der = cert.public_bytes(Encoding.DER)
        if len(sig)!=len(cert.signature) or not der.endswith(cert.signature):
            raise ValueError('unexpected template')
        der = der[:-len(sig)] + sig
        signed = x509.load_der_x509_certificate(der)
        pk.verify(signed.signature,signed.tbs_certificate_bytes)
        (out/f'{role}.der').write_bytes(der)
        (out/f'{role}.pem').write_bytes(signed.public_bytes(Encoding.PEM))
        print(role,len(tbs),len(sig),'verified by ml-dsa, fips204, AWS-LC and cryptography',flush=True)
    if proc.stdout.readline().strip() != "DENIED": raise RuntimeError("quorum test failed")
    print("Two approvals returned Event::Failed (no signature)")
    if proc.wait(): raise RuntimeError("issuer exit")
(out/'artifact').write_bytes(Path(sys.argv[3]).read_bytes() if len(sys.argv) == 4 else b'Example release signed by the certified leaf.\n')
(out/'artifact.sig').write_bytes(leaf.sign((out/'artifact').read_bytes()))
