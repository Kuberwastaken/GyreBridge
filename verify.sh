#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=${1:-evidence}
tmp=$(mktemp -d ./verify.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
openssl version
# Fixed validation instant inside this demo chain's validity interval.
openssl verify -x509_strict -check_ss_sig -attime 1790000000 -CAfile "$dir/root.pem" "$dir/leaf.pem"
for role in root leaf; do
  openssl x509 -in "$dir/$role.pem" -outform DER | cmp - "$dir/$role.der"
  openssl x509 -in "$dir/$role.pem" -pubkey -noout > "$tmp/$role.pub"
done
openssl pkey -pubin -in "$tmp/root.pub" -outform DER | cmp - "$dir/issuer.spki"
tail -c 1952 "$dir/issuer.spki" | cmp - "$dir/issuer.raw"
openssl pkeyutl -verify -rawin -pubin -inkey "$tmp/leaf.pub" -in "$dir/artifact" -sigfile "$dir/artifact.sig"
cat "$dir/artifact" > "$tmp/changed"
echo altered >> "$tmp/changed"
if openssl pkeyutl -verify -rawin -pubin -inkey "$tmp/leaf.pub" -in "$tmp/changed" -sigfile "$dir/artifact.sig" > /dev/null 2>&1; then
  echo 'Changed artifact accepted' >&2
  exit 1
fi
echo 'OpenSSL rejected the changed artifact'
lake build jury
for spec in 0:root 1:leaf; do
  .lake/build/bin/jury "$dir/members" "$dir/issuer.raw" "${spec%:*}" check "$dir/${spec#*:}"
done
lake env lean -s65536 --run Replay.lean "$dir"
