"""Export downloadable public fixtures and the small standalone Linux verifier."""
from pathlib import Path
import zipfile,shutil,hashlib
root=Path(__file__).resolve().parents[1]
dest=root/'docs/downloads'
for f in ['GyreBridge.pdf','Wire.lean','conflict/report.bin']:
    shutil.copyfile(root/f,dest/Path(f).name)
with zipfile.ZipFile(dest/'GyreBridge-Verify.zip','w',zipfile.ZIP_DEFLATED) as z:
    for f in ['bin/linux-x86_64/jury','LICENSE-MIT','licenses/Lean.txt','licenses/Lean-dependencies.txt','Wire.lean']:
        z.write(root/f,f)
    for d in ['conflict','evidence']:
        for f in sorted((root/d).iterdir()): z.write(f,f.relative_to(root))
    z.writestr('START.txt','''Linux x86-64 verification kit. No installation required.
Run in the extracted folder. The pins here are for demonstration only.

chmod +x bin/linux-x86_64/jury
bin/linux-x86_64/jury evidence/members evidence/issuer.raw bundle evidence Wire.lean
bin/linux-x86_64/jury conflict/members conflict/issuer.raw 1 audit conflict/report.bin

This kit only includes the verifier and public examples.
''')
(dest/'SHA256SUMS.txt').write_text(''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n' for f in sorted(dest.iterdir()) if f.name!='SHA256SUMS.txt'))
