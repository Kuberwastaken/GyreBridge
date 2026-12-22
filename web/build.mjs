// Rebuild the browser verifier from the same public files the native tests use.
import { build } from "esbuild";
import { readFileSync as read } from "node:fs";
import { fileURLToPath } from "node:url";
import { X509Certificate } from "node:crypto";
process.chdir(fileURLToPath(new URL(".", import.meta.url)));
const data = {};
for (const f of [
  "members",
  "issuer.raw",
  "root.tbs",
  "root.sig",
  "root.votes",
  "leaf.tbs",
  "leaf.sig",
  "leaf.votes",
  "artifact",
  "artifact.sig",
])
  data[f] = read("../evidence/" + f).toString("base64");
for (const f of ["members", "issuer.raw", "report.bin"])
  data["conflict/" + f] = read("../conflict/" + f).toString("base64");
for (const role of ["root", "leaf"]) {
  const key = new X509Certificate(read("../evidence/" + role + ".der")).publicKey
    .export({ type: "spki", format: "der" })
    .subarray(-1952);
  const off = read("../evidence/" + role + ".tbs").indexOf(key);
  if (off < 0) throw Error("missing key");
  data[role + ".offset"] = off;
}
await build({
  absWorkingDir: process.cwd(),
  entryPoints: ["verify.js"],
  outfile: "../docs/assets/verifier.js",
  bundle: true,
  platform: "browser",
  target: "es2020",
  minify: true,
  define: { FIXTURES: JSON.stringify(data) },
});
