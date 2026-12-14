"""Run from the repository root with the upstream base in local Git history."""
import hashlib
from math import isqrt
from pathlib import Path
import subprocess

base = "e66a17a019afe5dfe59047da033f276005e73301"
print("Upstream base", base)
for track in ("Track12", "Track19"):
    path = f"rhofloor/RhoFloor/Frontier/{track}.lean"
    orig = subprocess.check_output(["git", "show", f"{base}:{path}"]).decode()
    src = Path(path).read_bytes().decode()
    if track == "Track12":
        # Inline the factored proof, leaving the old theorem header intact.
        i = src.index("/-- Expose the existing affine-stepped erasure witness")
        j = src.index("  let N := n * n + n * n", i)
        k = src.index("  exact ⟨V₂, hV₂_codim, hV₂_deg2⟩", j)
        start = src.index("/-- **[HEADLINE A2", k)
        call = "  obtain ⟨V₂, hV₂_codim, hV₂_deg2⟩ := track12_affine_stepped_erasure C haff\n"
        end = src.index(call, start)
        src = src[:i] + src[start:end] + src[j:k] + src[end + len(call):]
    if src != orig:
        raise SystemExit(f"Unexpected edit to {path}")
    label = "matches upstream byte-for-byte after inlining" if track == "Track12" else "unchanged"
    print(track, label, hashlib.sha256(orig.encode()).hexdigest())

# Independent integer check of the floor threshold and strongest q for each m.
count = 0
for m in range(101):
    q = 0
    while (q + 1)**9 <= (2 * m)**4:
        q += 1
    for n in range(41):
        for t in range(n*n + 2):
            k = max(0, n - isqrt(2*t))
            if (k == 0) != (n*n <= 2*t):
                raise SystemExit(f"Threshold mismatch at {n=}, {t=}")
            if (k**9 <= (2*m)**4) != (max(0, n-q)**2 <= 2*t):
                raise SystemExit(f"Integer bound mismatch at {n=}, {t=}, {m=}")
            count += 1
print("Integer threshold and inversion checks passed for", count, "triples")
