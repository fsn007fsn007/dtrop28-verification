# dtrop(7) = 28: verification files

This repository holds the verification files for the paper

> Fahad Alasmari, *Exact Min-Plus Automaton Dimension for [7]-Roman Domination on Spine-and-Arm Trees: dtrop(7) = 28* (2026). DOI: [10.5281/zenodo.25825418](https://doi.org/10.5281/zenodo.25825418) (reserved; the Zenodo record goes live when the paper is published)

## Contents
| Path | What it is |
|---|---|
| `dtrop28_lean/` | Lean 4 formalization, pinned to Lean v4.14.0, core only, no Mathlib. It proves the fooling-set lower bound and the main theorem `d_trop_7_eq_28_general`, conditional on the certificate hypotheses `hCert` and `hUpper` (see Section 7 of the paper). |
| `verification/verify_standalone.py` | Standalone Python verifier with hard assertions. It reads only files in this repository. |
| `verification/bfs_central.c`, `bfs_data_central.h` | C program for the BFS closure and the saturation checks. |
| `verification/independent/` | An independent re-check, written from the paper's definitions alone. It contains a tree DP for the [7]-Roman domination number, checked against brute force; a check of all 784 certificate entries; and a comparison of the 28-state automaton with gamma on 13,323 trees. |
| `audit/PRIOR_ART_SWEEP.md`, `audit/prior_art_sweep/` | Logged novelty sweep: zbMATH Open, arXiv, MathSciNet MR Lookup. |
| `audit/REPRODUCIBILITY.md` | Expected outputs. |

## Reproduce
```bash
python3 verification/verify_standalone.py            # ALL_PASS
gcc -O2 -Wall -Wextra -Werror verification/bfs_central.c -o bfs_central && ./bfs_central
python3 verification/independent/indep_check.py dtrop28_lean
python3 verification/independent/stress_check.py dtrop28_lean
cd dtrop28_lean && lake build && lake env lean check_axioms.lean
```

## Scope
- The Lean theorem is conditional. Lean takes gamma as an abstract function. Its link to [7]-Roman domination (`hCert`, `hUpper`) is discharged by the programs above, not inside the Lean kernel.
- Novelty: the result was checked against the sources listed in `audit/PRIOR_ART_SWEEP.md` only. Because the ideas, proofs and code were generated with AI assistance (Muse by Meta; revised and re-checked with Claude Code by Anthropic), no claim of full novelty is made.

## License
Apache License 2.0.
