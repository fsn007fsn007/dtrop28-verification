# Reproducibility Guide

Every computational and formal verification claim for the main theorem `d_trop(7; G, φ) = 28` (Sections 2–7 of the paper) reproduces from a fresh checkout of this repository with **zero files outside the extracted repository** (`verification/verify_standalone.py` reads the bundled `verification/bfs_data_central.h` and `dtrop28_lean/DTrop28/Data28.lean`).

*(Note: Section 8 of the paper and its Figure 3 summarize a separate exploratory reconstruction audit whose raw data are not included here.)*

## Exact Commands (from the repository root)
```bash
# 1. Verify SHA-256 integrity of every file in the repository
sha256sum -c SHA256SUMS.txt

# 2. Run the standalone Python verifier (reads only bundled repository files, hard assertions)
python3 verification/verify_standalone.py

# 3. Compile and run the hardened C BFS + saturation verifier
gcc -O2 -Wall -Wextra -Werror verification/bfs_central.c -o bfs_central
./bfs_central

# 4. Clean-build and audit all 72 public theorems in the pinned Lean 4.14.0 formalization
cd dtrop28_lean && lake clean && lake build && lake env lean check_axioms.lean
```

## Expected Headline Outputs
- `sha256sum -c SHA256SUMS.txt`: all files `OK` (0 mismatches).
- `verify_standalone.py`: `ALL_PASS` (~14 s on an unloaded CPU), `2,160` direct path DP curves ($L \in [1,30]$), `21,600` first-principles `EEXC`, `8,960` mixed-arm exchange, `7,200` joint $(p,q)$-shift, `1,650` axis exchange, `3,150` DP30 admissibility checks, `21` brute-force, `1,463` single-arm, `506` multi-arm, `17` extreme, `784` `CERT28` entries ($|V| \in [3, 105]$ with asserted unique max `105` at `(11,15)`, asserted $\gamma \in [8, 355]$, asserted margins `{1:199, 2:85, 3:39, 4:36, 5:14, 6:2, 7:3}`), and hard SHA-256 assertions on both canonical digests.
- `./bfs_central`: `812` compatible combos, `9,899` reachable states, depth `38`, `8,037,988` transitions, `0` diff/det/inv/spurious16 failures, `435,556` saturation slice checks (`0` failures).
- `lake build && lake env lean check_axioms.lean`: `[10/11] Built DTrop28` (`0` errors, `0` warnings), `72/72` public theorems using only standard Lean axioms (`27` with `0` axioms; 16 private helper theorems covered transitively, 88 total `theorem` declarations).
