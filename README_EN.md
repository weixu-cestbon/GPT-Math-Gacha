# GPT Math Gacha

[中文](README.md) · [AI disclosure](AI_DISCLOSURE.md)

I joined a Goldbach project I found on Zhihu for fun, with spare server time and AI subscription capacity. I have no formal background in mathematics. These are side results from repeated GPT attempts at [GN32](https://www.goldbach.tech/?lemma=L-goldbach-gn32-tripartite-cocycle). The original question about sampling from prime pairs remains unsolved here.

1. [Finite group sampling](001-finite-group-sampling/) gives a criterion for recovery from entire product layers over finite p-groups.
2. [A cube with 176 occupied cells](002-tripartite-cube/) gives a construction and a small counting experiment. Optimality is outside the scope of this release.

Run `python3 002-tripartite-cube/count.py` with Python 3.10+. For Lean, install elan, then run `lake update`, `lake exe cache get`, and `sh verification/check.sh` from the repository root. Archived Lean checks were matched by source hash. The packaged Lake setup has not been retested from scratch.

No novelty or peer review is claimed. Corrections and references to prior work are welcome.
