"""Independent receipt and report verification using Python cryptography and hashlib."""
from hashlib import shake_256
from pathlib import Path
import argparse
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PublicKey

def require(ok, why):
    if not ok:
        raise ValueError(why)

def roster(raw):
    require(len(raw) == 10368, "roster length")
    keys = [raw[i:i+2592] for i in range(0,len(raw),2592)]
    require(len(set(keys)) == 4, "repeated key")
    return [MLDSA87PublicKey.from_public_bytes(k) for k in keys]

def context(pk, slot):
    require(len(pk) == 1952, "issuer length")
    return b'GB2'+bytes([slot])+shake_256(pk).digest(32)

def commitment(pk, slot, msg):
    return shake_256(pk+bytes([slot])+msg).digest(64)

def approvals(raw, pk, slot, msg, votes):
    keys, ctx = roster(raw), context(pk,slot)
    require(len(votes) == 13884, "vote length")
    last = -1
    for n in (0,4628,9256):
        i = votes[n]
        require(last < i < 4, "vote index")
        keys[i].verify(votes[n+1:n+4628],commitment(pk,slot,msg),ctx)
        last = i

def audit(raw, pk, slot, report):
    keys, ctx = roster(raw), context(pk,slot)
    require(len(report) == 18638, "report framing")
    i,j = report[:2]
    require(i != j and max(i,j)<4, "member indices")
    left,right = report[2:66],report[66:130]
    require(left != right, "equal commitments")
    for n,(who,digest) in enumerate(((i,left),(i,right),(j,left),(j,right))):
        keys[who].verify(report[130+4627*n:130+4627*(n+1)],digest,ctx)
    return i,j

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("members",type=Path)
    parser.add_argument("issuer",type=Path)
    parser.add_argument("slot",type=int)
    parser.add_argument("report",type=Path)
    args = parser.parse_args()
    print("Verified common members",audit(args.members.read_bytes(),args.issuer.read_bytes(),
                                           args.slot,args.report.read_bytes()))
