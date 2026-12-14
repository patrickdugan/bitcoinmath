#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
audit_log="$(mktemp)"
trap 'rm -f "$audit_log"' EXIT
lake exe cache get
lake build --wfail +RhoFloor.Frontier.Track12Track19
lake env lean --stdin <<'LEAN' | tee "$audit_log"
import RhoFloor.Frontier.Track12Track19
#print axioms RhoFloor.Frontier.Track12.track12_affine_stepped_erasure
#print axioms RhoFloor.Frontier.Track12Track19.affine_eval_to19
#print axioms RhoFloor.Frontier.Track12Track19.allWires_to19
#print axioms RhoFloor.Frontier.Track12Track19.wireZ2_to19
#print axioms RhoFloor.Frontier.Track12Track19.circuit_eval_to19
#print axioms RhoFloor.Frontier.Track12Track19.circuit_size_to19
#print axioms RhoFloor.Frontier.Track12Track19.f2MM_eq
#print axioms RhoFloor.Frontier.Track12Track19.derivIter_eq
#print axioms RhoFloor.Frontier.Track12Track19.degree_iff
#print axioms RhoFloor.Frontier.Track12Track19.tensorRank_eq
#print axioms RhoFloor.Frontier.Track12Track19.sharp_subspace_tensor_rank_le
#print axioms RhoFloor.Frontier.Track12Track19.deg3_sharp_tensor_rank_le
#print axioms RhoFloor.Frontier.Track12Track19.affine_stepped_sharp_tensor_rank_le
LEAN
python3 - "$audit_log" <<'PY'
import re
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", s)
assert len(entries) == 13, (len(entries), s)
assert len({name for name, _ in entries}) == 13
for name, axioms in entries:
    used = {a.strip() for a in axioms.split(",") if a.strip()}
    assert used <= allowed, (name, used - allowed)
print("BM02_AXIOM_AUDIT_PASS (13 declarations)")
PY
