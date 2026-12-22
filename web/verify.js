import { ml_dsa65, ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import { shake256 } from "@noble/hashes/sha3.js";
const data = FIXTURES;
const bytes = (k) => Uint8Array.from(atob(data[k]), (c) => c.charCodeAt(0));
const hash = (x, dkLen) => shake256(x, { dkLen });
const join = (...parts) => new Uint8Array(parts.flatMap((p) => Array.from(p)));
const context = (issuer, slot) => join([71, 66, 50, slot], hash(issuer, 32));
const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
const member = (members, i) => members.slice(i * 2592, (i + 1) * 2592);
function vote(members, issuer, slot, i, msg, sig) {
  return i < 4 && ml_dsa87.verify(sig, msg, member(members, i), { context: context(issuer, slot) });
}
function receipts(role, issuer, tbs, slot) {
  const votes = bytes(role + ".votes"),
    keys = bytes("members");
  const digest = hash(join(issuer, [slot], tbs), 64);
  let last = -1;
  for (let n = 0; n < 3; n++) {
    const start = n * 4628,
      i = votes[start];
    if (i <= last || !vote(keys, issuer, slot, i, digest, votes.slice(start + 1, start + 4628)))
      return false;
    last = i;
  }
  return true;
}
function keyOf(role, tbs) {
  const start = data[role + ".offset"];
  return tbs.slice(start, start + 1952);
}
function verifyFile(content) {
  const issuer = bytes("issuer.raw"),
    root = bytes("root.tbs"),
    leaf = bytes("leaf.tbs");
  return [
    eq(keyOf("root", root), issuer) &&
      ml_dsa65.verify(bytes("root.sig"), root, issuer) &&
      ml_dsa65.verify(bytes("leaf.sig"), leaf, issuer),
    receipts("root", issuer, root, 0) && receipts("leaf", issuer, leaf, 1),
    ml_dsa65.verify(bytes("artifact.sig"), content, keyOf("leaf", leaf)),
  ];
}
function verifyReport(report) {
  if (report.length !== 18638) return [false, false, false];
  const [i, j] = report,
    left = report.slice(2, 66),
    right = report.slice(66, 130);
  const keys = bytes("conflict/members"),
    issuer = bytes("conflict/issuer.raw");
  const one = (who, n, d) =>
    vote(keys, issuer, 1, who, d, report.slice(130 + n * 4627, 130 + (n + 1) * 4627));
  return [
    i < 4 && j < 4 && !eq(member(keys, i), member(keys, j)) && !eq(left, right),
    one(i, 0, left) && one(i, 1, right),
    one(j, 2, left) && one(j, 3, right),
  ];
}
window.gyre = { bytes, verifyFile, verifyReport };
