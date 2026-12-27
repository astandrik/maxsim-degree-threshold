# Reproducing the MaxSim reductions

The software includes 53 proof modules and one import root, two executable encoders, synthetic inputs and numerical reference outputs.

## Reproduce

If available, run `shasum -a 256 -c SHA256SUMS` in the fresh unpacked root. The SHA of the ZIP is supplied separately. Use an empty extraction directory, Python 3.11 or newer (standard library) and Lean 4.37.1. The exact Mathlib revision is in `lean/lakefile.toml`. The normal network preparation steps fetch Mathlib and its published cache. They require an existing Lean toolchain manager. From the unpacked root run

```sh
cd lean
lake update
lake exe cache get
cd ..
LEAN_NUM_THREADS=1 python3 -IB check/reproduce.py --fresh
python3 -IB check/replay_examples.py
```

A separate offline path for the matching Research Lab runtime is available. Choose this path instead of the network preparation above if such a runtime already exists.

```sh
LEAN_NUM_THREADS=1 python3 -IB check/reproduce.py --runtime "$RT" --fresh
python3 -IB check/replay_examples.py
```

Here `RT` contains `sdk/bin`, the prebuilt `lib/<library>` trees and `ready.json` for the exact pinned SDK. In this mode only the unpacked copy's Lake configuration is replaced with local path dependencies. Preparation does not rebuild or alter the supplied library. Start from an empty extraction for each run. A source build and kernel replay can take time and memory. Do not run leanchecker without an explicit target. The full replay applies to the aggregate `MaxSim` import. The per-module check also verifies coverage against the manifest.

The script refuses a mismatched toolchain, reused project objects by default, changed source bytes, a missing module, a changed type on the named list, unexpected axioms, or a missing axiom report. It tests nine negative controls. It writes local logs in `verification/` and a final `verified.json` only after success. Omitting `--fresh` disables the additional replay from the empty kernel environment. The interactive build from the authors' workspace is not required.

## Main declarations

- `MaxSim.Four.four_reduction` starts with an arbitrary nonempty list of three-literal clauses, with signed repetitions allowed. The executable functions `wire`, `num`, `inputQ`, `inputC`, `inputY` in the same namespace build the four-dimensional input. In `EmitFour.lean` the descriptive labels support a separate reconstruction of the incidences. The input itself contains no prescribed graph. `Four.same_screen` checks the equality of the two computed filters, and `Four.flip_loses` handles a single binary change.
- `MaxSim.Four.unique_strong` gives a singleton set of near-maximizers per token for scores above U−g. `Four.decisive` proves the row margin for scores at least T−g/4. `Four.tie_world`, `Four.illegal_loss` and `Four.height_list` cover the extra assertions on ties, discrete deficits and integer encodings.
- `MaxSim.Tracks.list_screen`, `discrete`, `perturb`, `exact_tie` and `optimal` (all in `MaxSim.Tracks`) are the new five-dimensional checks including the closed expression for the YES optimum.
- `MaxSim.Reads.lower` is a general sensitive-coordinate inequality. `MaxSim.Reads.four_price` and `MaxSim.Reads.five_price` give the exact feasibility of a worst-case expected read budget for both continuous and binary worlds on the two constructed families. Only the winner ID is requested.

- `MaxSim.Ranking.exact_batch` and `MaxSim.Model.needed_iff` give the least one-batch read set with ID-prioritized scores. The input is a product of independent Euclidean balls.
- `MaxSim.Body.sharp`, `MaxSim.Body.normal_ray`, `MaxSim.Shape.smooth_iff` and `MaxSim.Shape.strict_iff` distinguish tie conventions and smoothness.
- `MaxSim.Model.two_slots`, `MaxSim.Model.test_iff`, `MaxSim.Model.prefix_matching` and `MaxSim.Model.promised_matching` give the matching reductions. `MaxSim.Model.relaxed_screen` is one-sided.
- `MaxSim.SAT.decision` covers the basic rectangular construction. `MaxSim.Cubic.reduction` starts with arbitrary raw triples, constructs actual six-dimensional rational data and a known rival, and proves the gap and incidence claims. `MaxSim.Cubic.query_correct`, `centre_correct` and `rival_correct` validate the computable integer packets.
- `MaxSim.Tracks.five_reduction` proves the corresponding strengthened statement in five coordinates for nonempty clause lists. It keeps the radius and degree conclusions and proves a gap at least 1/(524288 M^5), with M the number of rows. The quantitative witness statements in four dimensions are in `MaxSim/Strong.lean`.
- `MaxSim.Radical.compare_roots` encodes square-root-sum comparison at degree two with unit directions, a growing dimension and a common input-dependent radius. This is a separate arithmetic control.
- `MaxSim.Cubic.depth`, `MaxSim.Cubic.randomized` and `MaxSim.Cubic.randomized_upper` quantify the ID-only probe consequences.

The capitalization and all fully qualified names are pinned in `check/manifest.json`. The 188 target signatures and 889 named outputs can also be inspected in `check/reference.json`. `lean/Contract.lean` is a separate client checking 29 full types. `lean/Emit.lean` emits exact integer packets from small signed CNFs. The cross-language checks compare exact rational numbers and use integer square-root bounds for the small assignment oracle. The 5D checks omit the empty formula. The 6D encoder handles that case too. A diagnostic converts already computed scalars to binary64 to demonstrate loss of graph edges or spurious extra edges.

## Additional tests in this version

The reproduction script runs `Emit.lean` on `check/five-samples.json` and compares all five-dimensional coordinates with `check/five-vectors.json`. The optimizer in `check/five.py` recomputes the graph and eliminates row assignments using rational arithmetic and integer enclosures at scale 2^128. It recomputes the optimum on the retained assignments after each reset. Discarded assignments obey a separate, directly checked upper bound. The control cases include a formula with repeated literals, a tautology and a contradiction.

The `EmitFour.lean` program reads `check/four-samples.json`. The independent `check/four.py` starts from the coordinates and public row and token labels. It rebuilds both filters, solves the two projection equations, validates the conflict and path structure and detects the cyclic links. A propositional solver counts valid orientations independently of the clause-truth enumeration. For each token in a chosen winning orientation, a row with just that one successful witness forces a loss after a reset or single sign flip. The check also recomputes a rational tie scale for each YES input and compares all 4,914 list alternatives to their actual displacements, including a direct check against other tokens on the selected witness rows. These are structural checks on the recorded examples. The executable control does not enumerate arbitrary real worlds.

The proof modules for the earlier 6D family, the least batch, capped supports and the square-root comparison are retained so that the separate related results can be checked in the same build.

## Scope

The formal statements use real scores and finite products. The kernel checks the SAT-to-MaxSim equivalence, input formulas and numerical bounds, including a constructive encoder. The known hardness of 3-SAT, the bit-operation running time argument for this encoding, the polynomial algorithms for weighted matching, and the literature assessment are external mathematical reasoning. The kit does not implement a production retrieval engine or establish any system speedup. The angular relaxation is one-sided at high degree.
