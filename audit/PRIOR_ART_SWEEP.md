# Prior-art sweep, 2026-12-31T07:04:39 UTC

## Sources and access
- **zbMATH Open:** queried through its public API (`api.zbmath.org/v1/document/_search`), 27 queries. The full results are in `prior_art_sweep/zbmath_sweep.json`, and the script is `zbmath_sweep.py`.
- **arXiv:** queried through its API (`export.arxiv.org`), 8 queries. Results are in `prior_art_sweep/arxiv_sweep.txt`.
- **MathSciNet:** the full search redirects to an institutional login, so it was **not accessed**. Only the free MR Lookup (title match) was used, with these title queries: "Roman domination automaton/transfer/tropical/grid", "k-Roman domination", "min-plus automata", and author Brezovnik. None of them returned a relevant hit.

## zbMATH Open queries (total hits)
| query | hits |
|---|---|
| `"[k]-Roman domination"` | 18 |
| `"k-Roman domination"` | 18 |
| `"[7]-Roman"` | 0 |
| `"7-Roman domination"` | 0 |
| `Roman domination & automat*` | 9 |
| `Roman domination & "transfer matrix"` | 1 |
| `Roman domination & "min-plus"` | 0 |
| `Roman domination & tropical` | 1 |
| `Roman domination & caterpillar*` | 6 |
| `Roman domination & "dynamic programming" & tree*` | 3 |
| `Roman domination & algorithm & tree*` | 44 |
| `"triple Roman domination" & tree*` | 7 |
| `"double Roman domination" & algorithm` | 16 |
| `domination & "weighted automat*"` | 6 |
| `domination & "min-plus" & automat*` | 0 |
| `domination & tropical & automat*` | 4 |
| `"min-plus automat*" & dimension` | 0 |
| `"weighted automat*" & "minimal" & "state" & tropical` | 0 |
| `"tropical rank" & Hankel` | 0 |
| `"Barvinok rank"` | 10 |
| `"fooling set" & tropical` | 1 |
| `"fooling set" & "weighted automat*"` | 0 |
| `domination & "Hankel matrix"` | 0 |
| `"transfer matrix" & domination & tree*` | 0 |
| `Roman domination & pathwidth` | 2 |
| `"Roman domination" & "clique-width"` | 8 |
| `"spine" & "arm" & tree* & domination` | 0 |

## Findings
- **The question itself:** no document determines the minimal dimension of a min-plus (tropical) weighted automaton for any Roman-type domination parameter. There are 0 hits for "[7]-Roman", for "Roman domination" with "min-plus", and for min-plus automaton dimension. The few "Roman domination & automat*" hits are only conference-proceedings volumes.
- **Closest prior works:**
  - Rao and Talon (DMTCS 2019, Zbl 1441.05175) use (min,+) transfer matrices to compute the Roman domination numbers of grids.
  - Brezovnik and Žerovnik (arXiv 2026, a series of 4 preprints) study [k]-Roman domination on cylindrical and toroidal grids.
  - Klavžar and Žerovnik (1996) treat fasciagraphs and rotagraphs.

  These works compute values. They do not study minimal automaton dimension. The first two are now cited in Section 9.
- **Fooling sets and tropical rank:** Barvinok-rank and fooling-set literature exists (Develin–Santos–Sturmfels; Shitov). It is already cited.

## Status
The search found no prior determination. Because MathSciNet was not fully searched, the paper keeps `STATUS_UNKNOWN` and makes no priority claim. To close this item, the owner (or someone with MathSciNet access) should run the same queries in MathSciNet and add the results here.
