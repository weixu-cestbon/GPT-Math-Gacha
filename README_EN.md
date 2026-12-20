# AI-Assisted Mathematical Explorations

[中文](README.md) · [AI disclosure](AI_DISCLOSURE.md)

## Background

I learned about a community effort to prove Goldbach’s conjecture through Zhihu. I joined out of personal interest, using spare server capacity and existing AI subscriptions.

Some of the original problems remain open in this project. In trying to solve them, AI models produced related results that can be studied independently. I collected the statements, proof scripts and experiments here so others can check them and build on them.

I have no formal training in mathematics. I choose the questions, provide computing resources and organize the materials. AI generated most of the mathematical arguments, Lean proofs, programs and documentation. This work has not undergone peer review, and its novelty remains uncertain. Corrections and references to prior work are welcome.

## Two questions arising from GN32

[GN32](https://www.goldbach.tech/?lemma=L-goldbach-gn32-tripartite-cocycle) asks whether cells selected by prime pairs uniquely determine a structured three-dimensional table. Neither result below resolves that question.

1. [Finite group sampling](001-finite-group-sampling/) gives a necessary and sufficient condition for recovery from complete product layers over finite p-groups. The proof is formalized in Lean.
2. [A cube with 176 occupied cells](002-tripartite-cube/) gives a Lean-verified construction under parity and line constraints. A Python program checks the counts. Whether 176 is optimal is a separate question.

## Reproduction

Run `python3 002-tripartite-cube/count.py` with Python 3.10 or later. To check the proofs, install [elan](https://github.com/leanprover/elan) and run the following commands from the repository root.

```sh
lake update
lake exe cache get
sh verification/check.sh
```

The project uses Lean 4.36.0 and the Mathlib v4.36.0 revision. Both files were checked on two machines. Their SHA-256 hashes match the archived verification records. The packaged Lake configuration has not yet been tested in a fresh environment.
