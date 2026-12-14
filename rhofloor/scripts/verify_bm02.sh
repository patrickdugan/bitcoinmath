#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

modules=(RhoFloor.Frontier.{Track12,Track19,Track12Track19})
lean --version
lake --version
sha256sum lean-toolchain lakefile.toml lake-manifest.json RhoFloor/Frontier/Track{12,19,12Track19}.lean \
  scripts/{Axioms.lean,BM02Checks.lean,verify_bm02.sh}
lake exe cache get
lake build --wfail +RhoFloor.Frontier.Track12Track19
lake env lean -DwarningAsError=true RhoFloor/Frontier/Track12Track19.lean
lake env lean -DwarningAsError=true scripts/BM02Checks.lean
echo BM02_CONTRACTS_PASS

# Replay one module per process to bound peak memory.
for module in "${modules[@]}"; do
  lake env leanchecker -v "$module"
done
echo BM02_REPLAY_PASS

# Audit all kernel declarations, including private proofs and generated definitions.
lake env lean --run scripts/Axioms.lean "${modules[@]}"

# Also emit human-readable types and axiom receipts for the public additions.
python3 - <<'PY'
import re
import subprocess
from pathlib import Path

bridge = "RhoFloor.Frontier.Track12Track19"
source = Path("RhoFloor/Frontier/Track12Track19.lean").read_text()
names = ["RhoFloor.Frontier.Track12.track12_affine_stepped_erasure"]
names += [f"{bridge}.{n}" for n in re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M)]
if len(names) < 25 or len(set(names)) != len(names):
    raise SystemExit("Missing or duplicated BM-02 declarations")
commands = [f"import {bridge}"]
for name in names:
    commands.extend([f"#check {name}", f"#print axioms {name}"])
result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                        input="\n".join(commands) + "\n", text=True, stdout=subprocess.PIPE)
print(result.stdout, end="")
result.check_returncode()
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                     result.stdout)
if sorted(name for name, _ in entries) != sorted(names):
    raise SystemExit("Incomplete #print axioms output")
for name, axioms in entries:
    used = {a.strip() for a in axioms.split(",") if a.strip()}
    if used - allowed:
        raise SystemExit(f"{name} uses {used - allowed}")
print(f"BM02_AXIOM_AUDIT_PASS ({len(entries)} public theorems)")
PY
