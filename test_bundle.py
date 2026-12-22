"""Integration tests against the packaged public pins, without changing the originals."""
from pathlib import Path
import os
from tempfile import TemporaryDirectory
import shutil, subprocess
from audit import approvals, require

def call(d, message, expect):
    cmd = [os.environ.get('GYRE_JURY', '.lake/build/bin/jury'),'evidence/members','evidence/issuer.raw','bundle',d,message]
    p = subprocess.run(cmd,capture_output=True,text=True,timeout=60)
    if expect:
        require(p.returncode==0,p.stderr)
    else:
        require(p.returncode!=0 and 'bundle rejected' in p.stderr,p.stderr or p.stdout)

with TemporaryDirectory(dir='.') as t:
    d=Path(t)/'chain'
    shutil.copytree('evidence',d)
    call(d,'Wire.lean',True)
    require((d/'artifact').read_bytes()==Path('Wire.lean').read_bytes(),'wrong release')
    call(d,'Gate.lean',False)
    for slot,role in enumerate(['root','leaf']):
        approvals((d/'members').read_bytes(),(d/'issuer.raw').read_bytes(),slot,
                  (d/f'{role}.tbs').read_bytes(),(d/f'{role}.votes').read_bytes())
        for ext in ['der','tbs','sig','votes']:
            p=d/f'{role}.{ext}'
            data=p.read_bytes()
            p.write_bytes(data[:-1]+bytes([data[-1]^1]))
            call(d,'Wire.lean',False)
            p.write_bytes(data)
    (d/'artifact.sig').write_bytes((d/'leaf.sig').read_bytes())
    call(d,'Wire.lean',False)
    print('Pinned bundle accepted. Ten substitutions rejected. Six receipts independently verified.')
