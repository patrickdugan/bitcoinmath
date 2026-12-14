"use strict";
// Offline deterministic CCG-18 receipt verifier. Node 18+, no dependencies.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const { spawnSync } = require("node:child_process");
const dir = __dirname;
function gitBlob(bytes) {
  return crypto.createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex");
}
function checkFile(name, expected) {
  const bytes = fs.readFileSync(path.join(dir, name));
  if (bytes.length !== expected.bytes || gitBlob(bytes) !== expected.blob)
    throw new Error(`Pinned blob mismatch: ${name}`);
  return bytes;
}
function checkedChild(args, timeout) {
  const child = spawnSync(process.execPath, args, { cwd: dir, timeout, maxBuffer: 16 * 1024 * 1024 });
  if (child.error || child.status !== 0)
    throw new Error(`Node check failed for ${args.join(" ")}: ${child.error || child.signal || child.status}\n${child.stderr || ""}`);
  return child.stdout;
}
function main() {
  const args = process.argv.slice(2);
  if (args.some(a => a !== "--hash-only" && a !== "--static")) throw new Error("Use --hash-only and/or --static");
  const hashOnly = args.includes("--hash-only"), manifest = JSON.parse(fs.readFileSync(path.join(dir, "ccg18_manifest.json"), "utf8"));
  const stages = [];
  for (const e of manifest.stages) {
    if (!/^[a-k]$/.test(e.letter)) throw new Error("Invalid manifest stage");
    const stem = `joint18${e.letter}`;
    checkFile(`${stem}.js`, e.source);
    const expected = checkFile(`${stem}_receipt.json`, e.receipt);
    if (JSON.parse(expected).status !== e.status) throw new Error(`Receipt status mismatch: ${stem}`);
    if (!hashOnly && !checkedChild([`${stem}.js`], 180000).equals(expected)) throw new Error(`Receipt replay mismatch: ${stem}`);
    stages.push({ stage: e.letter, status: e.status, replay: hashOnly ? "not_run" : "byte_identical" });
  }
  let staticChecks = null;
  if (args.includes("--static")) {
    staticChecks = { js: 0, json: 0 };
    for (const name of fs.readdirSync(dir).sort()) {
      if (name.endsWith(".js")) { checkedChild(["--check", name], 30000); staticChecks.js++; }
      if (name.endsWith(".json")) { JSON.parse(fs.readFileSync(path.join(dir, name), "utf8")); staticChecks.json++; }
    }
  }
  console.log(JSON.stringify({ status: "PASS", node: process.version, manifestCommit: manifest.commit, stages, staticChecks }, null, 2));
}
try { main(); } catch (error) { console.error(error.message); process.exitCode = 1; }
