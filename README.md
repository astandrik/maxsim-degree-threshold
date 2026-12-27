# A Degree Threshold for Multi-Vector Search under Uncertainty

[Preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.maxsim-degree-threshold) · [Paper DOI](https://doi.org/10.83249/rx83-yn21) · [Software 1.0.0](https://doi.org/10.5281/zenodo.25688659) · [Reproduction instructions](REPRODUCE.md)

Anton Standrik · [ORCID 0009-0004-3091-4951](https://orcid.org/0009-0004-3091-4951) · 27 December 2026

A query has multiple vectors. Each one selects the document vector with the largest inner product. If the original document vectors are hidden, can a completion consistent with their summaries beat a fixed rival?

One inexpensive filter leaves a graph of possible row–token pairs. If every token has at most two surviving rows, a weighted matching decides the threshold question. At three rows per token the decision is NP-hard already in four dimensions, even with rational unit queries whose pairwise inner products exceed 1/4. The continuous model uses a promised gap on the optimum. Two explicit positions per token give an exact NP-complete list problem without that promise.

## Run a small check

From the root of a clean release, run the following with Python 3.11 or later. It uses the standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB check/plan.py
python3 -IB check/five.py
```

The first command checks the release contents. The second checks the Lean sources and their manifest. The third reconstructs score intervals on five synthetic instances from the included coordinates. Compare its JSON to [results/opt5.json](results/opt5.json). To regenerate the vectors and check the mathematics with the Lean kernel, follow [the complete instructions](REPRODUCE.md). The toolchain is Lean 4.37.1 with [pinned Mathlib](lean/lakefile.toml).

## Proof map

| Claim | Entry point |
|---|---|
| Four-dimensional reduction and explicit rational encoding | [Four.lean](lean/MaxSim/Four.lean) and [ListBits.lean](lean/MaxSim/ListBits.lean) |
| A row with a quantitative lead for each token | [Strong.lean](lean/MaxSim/Strong.lean) |
| Continuous versus two-point alternatives | [Slide.lean](lean/MaxSim/Slide.lean) and [Lists.lean](lean/MaxSim/Lists.lean) |
| Five-dimensional construction, exact optimum and rational tie | [FiveCode.lean](lean/MaxSim/FiveCode.lean), [Optimum.lean](lean/MaxSim/Optimum.lean) and [FiveReview.lean](lean/MaxSim/FiveReview.lean) |
| Assignment values, two-slot costs and precision under a promise | [Two.lean](lean/MaxSim/Two.lean) and [Promise.lean](lean/MaxSim/Promise.lean) |
| Winner identification with adaptive reads | [Prices.lean](lean/MaxSim/Prices.lean) |
| External type assertions | [Contract.lean](lean/Contract.lean) |
| Cross-checks of emitted coordinates | [four.py](check/four.py) and [five.py](check/five.py) |

The archive includes related results on least batches and six-dimensional encodings. The 54 modules, including the aggregate import, cover 542 named theorems. The audit checks 889 declarations, 188 selected signatures and 29 type assertions. The reductions and inequalities are formalized. The time analysis, the standard hardness of 3-SAT and the general weighted matching algorithm are mathematical ingredients of the paper. All numerical instances are synthetic. The results do not measure database latency.

## Attribution

Anton Standrik set the research question, directed the study and takes responsibility for this release. GPT-6 in Codex developed algorithms, proofs, formalizations, code, tests, analysis, figures and text. GPT-6.3 Astra in OpenResearch contributed five rounds of AI review, the tie examples, the five-dimensional optimum formula, the two-choice formulation and the single-token witness argument. No external human peer review is claimed.

The original software, Lean sources, synthetic fixtures and documentation in this repository are available under the [MIT License](LICENSE). The preprint has separate distribution terms. Lean and Mathlib are external dependencies and retain their respective licenses.
