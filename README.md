# Erdős Problem 1132: nested interpolation nodes

This Lean 4 project concerns [Erdős Problem 1132](https://www.erdosproblems.com/1132), as cataloged by Thomas F. Bloom. Let `L_n(x)` be the sum of the absolute values of the Lagrange basis polynomials for the first `n` terms of an injective sequence of nodes in `[−1, 1]`. The first question asks whether some `x ∈ (−1, 1)` satisfies `L_n(x) > (2/π) log n − O(1)` for infinitely many `n`. The absolute-constant reading of this question follows [Erdős Problems AI](https://erdosproblems.ai/wiki/problems/polynomials/E1132), a wiki maintained by Plasma AI, and Erdős's own statements cited below. This project proves that, for every such sequence, the excess of `L_n(x)` over `(2/π) log n` is unbounded at the points of a comeager set:

```
for every injective sequence of nodes in [−1, 1], the set of x ∈ (−1, 1) with
    limsup_{n→∞} (L_n(x) − (2/π) log n) = +∞
is comeager in (−1, 1).
```

In particular, some interior point satisfies `L_n(x) > (2/π) log n − C` infinitely often with the same constant `C = 0` for every sequence. This answers the first question, with an absolute constant, for the prefixes of one sequence, the setting of Bloom's catalog.

For the second question, the build also proves `limsup_{n→∞} L_n(x) / log n ≥ 2/π` for Lebesgue-almost every `x ∈ (−1, 1)` and every such sequence (`Erdos1132.nested_sharp_limsup`, in `Erdos1132/SecondQuestion.lean`). It specializes to prefixes an earlier theorem on triangular arrays, credited below, and uses the same `lebesgue` definition as the first theorem. Both Lean statements concern prefixes of one sequence, not the triangular arrays with independently varying rows of Erdős's papers.

`Challenge.lean` states the first theorem with only Mathlib imports, and `Solution.lean` proves it. Comparator checks only this theorem; the default build also checks the second.

Plasma AI found the proof of the first theorem and wrote the Lean formalization with AI agents, which also ported the vendored library. The argument is Plasma AI's, apart from the local estimates credited below. Plasma AI has reviewed the proof internally. `formalization.yaml` records the models and tools used in each phase.

The [companion paper](paper/nested_lebesgue_functions.pdf) and the Markdown [blueprint](blueprint/nested_nodes.md) give a parallel written proof of the first theorem. The Lean proof follows the route described in the next section, in the blueprint's Lean proof outline and in Section 7 of the paper. The written proof shares its gap obstruction but compares the densities of nested rows differently and ends by summing over a geometric sequence of rows.

This formalization has been [registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000010).

## The argument

The Lean proof of the unbounded additive excess runs as follows.

**Retained interval.** Assume an eventual bound `L_n(x) ≤ (2/π) log n + C` throughout an interior interval. Positive local density supplies two nodes inside the interval that are retained as endpoints of a fixed interval in all late prefixes (`not_eventually_bounded_prefix`, `exists_retained_interval`).

**Gap statistics.** A weighted energy estimate forces the right derivative and the negative of the left derivative of the Lebesgue function to approach their positive upper bound at all but `o(n)` nodes in the retained interval. Rescaled interpolants then have sine rigidity, excluding short gaps in normalized mass at the good nodes. Quadrature bounds the total mass by the node count plus `o(n)` using a Lipschitz cutoff. The resulting gap statistics control the number of short and long gaps and the total physical length of the long ones (`tendsto_deficientJumpNodes_card_div`, `eventually_good_gap_mass`, `densityMass_le_pointsIn`, `critical_gap_statistics`).

**Density comparison.** Lean compares the local densities of rows `n` and `m = ⌊(1 + ε)n⌋` using a scaled log-potential difference at two fixed heights. Each added node costs at most one in the unnormalized difference. Taking `ε` small makes the scaled density in the new row at most `5/4` of the old one, and integration gives the same comparison of gap masses (`nested_density_comparison`, `nested_densityMass_comparison`).

**Gap packing.** Gap packing then bounds insertions by `o(n)`. If the retained interval always has at least `d n` nodes eventually, the function `count(n) − c n`, with `0 < c < d`, attains a minimum on each late tail. Such minima force linear growth between `n` and `m` arbitrarily late, a contradiction. Baire category gives the comeager conclusion from the resulting local exceedances (`not_nested_gap_statistics`, `frequently_linear_increment`, `residual_unbounded_of_interval`).

## Literature and scope

Erdős's [1958 paper](https://users.renyi.hu/~p_erdos/1958-14.pdf#page=3) announces the fixed-point bound with an absolute loss as (9), without a proof. His [1961 paper](https://www.renyi.hu/~p_erdos/1961-20.pdf#page=2) proves the sharp global maximum bound up to a bounded loss and returns to the fixed-point bound as an open possibility in (4). Both questions appear on p. 68 of his [1968 paper](https://users.renyi.hu/~p_erdos/1967-20.pdf#page=4) for triangular arrays whose rows may vary independently. The absolute-constant reading is also explicit in §2.43 of the conference booklet [*Some of Paul's favorite problems*](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf).

Erdős and Vértesi's 1981 [*On the Lebesgue function of interpolation*](https://www.renyi.hu/~p_erdos/1981-18.pdf), Theorem 2.1, gives a logarithmic lower bound outside row-dependent exceptional sets of prescribed measure, with a coefficient depending on the permitted measure. Their earlier [divergence theorem](https://www.renyi.hu/~p_erdos/1981-03.pdf) gives an unboundedness consequence for the unnormalized Lebesgue function almost everywhere, as discussed in [Bloom's forum](https://www.erdosproblems.com/forum/thread/1132#post-2695).

Tao's Corollary 1.11 and Remark 1.12 ([version 3](https://arxiv.org/html/2603.21453v3)) give a comeager set of points attaining `(2/π) log n − ω(n)` infinitely often for arbitrary arrays and any prescribed loss `ω(n) → ∞`. The written proof here uses the local density estimates from [Theorem 4.1](https://arxiv.org/html/2603.21453v3#S4.Thmtheorem1), whose part (i) proof Tao credits to Nat Sothanaphan, including the normalization in (4.11).

Qiyuan Gu's September 5, 2026 [public proof claim](https://www.erdosproblems.com/forum/thread/1132/proof-claims#proof-claim-259) covers arbitrary triangular arrays. It claims the almost-everywhere bound `limsup_{n→∞} L_n(x) / log n ≥ 2/π`, and recurrent bounded loss with a constant allowed to depend on the array and the point. The latter covers the weaker first question used by Formal Conjectures. The [version 9 deposit](https://doi.org/10.5281/zenodo.22646508) of September 7, 2026, credited to Anonymous, supplies the Lean archive [`erdos-1132-lean.zip`](https://zenodo.org/records/22646508/files/erdos-1132-lean.zip). Its `checks/FormalConjecturesBridge.lean` proves the nested extended-real quotient bound at lines 64–81 and the nested weaker additive benchmark at lines 44–62, using the explicit product formula. `Erdos1132.nested_sharp_limsup` instead applies the vendored array theorem to prefix rows. The deposit's companion note gives counterexamples to a universal additive constant for unrestricted arrays and leaves the uniform nested question open. The additive-excess proof here uses local estimates from the deposit.

Camille Pouchol's Theorem 1.1 ([version 2](https://arxiv.org/abs/2607.01836v2)) gives a square-root lower bound along a subsequence for the global Lebesgue constants of Leja sequences on `[−1, 1]`. A [Botnet proof note](https://botnet.com/posts/daa46e96-0087-4ba1-b59e-40ffbac2a105) presents bounded-loss recurrence at a fixed point and almost everywhere for one dyadic Chebyshev–Lobatto ordering, along prefix lengths `2^m + 1`.

Przemyslaw Chojecki's [notes of May 9, 2026](https://raw.githubusercontent.com/przchojecki/agentic-erdos/99fe0abcabd912deccba3ac81b8c0c6091897dcb/notes/ep1132.md) propose a prefix-stability lemma and leave it open. De Bruijn and Erdős ([1949, §3](https://users.renyi.hu/~p_erdos/1949-13.pdf)) use gap survival under insertion to bound the largest gap of prefixes on a circle.

To our knowledge, the universal nested unbounded-excess theorem and its consequence with the absolute constant `C = 0` are new. The "to our knowledge" novelty claim reflects a targeted search on November 25, 2026 of Bloom's entry and discussion, Erdős Problems AI, the prior mathematical and Lean work cited here, arXiv and Tao's indexed citations, public GitHub repositories and formalization collections, the public Lean Zulip archive, MathOverflow, and web indexes.

As a side result, the addendum `blueprint/sublogarithmic_excess.md` proves a further strengthening in prose for each fixed positive scale `w_n = o(log n)`, outside the Lean development and the Comparator selection.

## Publication layout

`Challenge.lean` states the result using only Mathlib imports. Its `sorry` is deliberate: this file is the statement to be audited, not the proof. `lebesgue` sums the absolute values of Mathlib's `Lagrange.basis` polynomials and follows the definition in [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/1c24583ea073e86bd5031907bcbbd7ea1ca70d70/FormalConjectures/ErdosProblems/1132.lean) (commit `1c24583ea0`). Row `n` consists of `nodes 0, …, nodes (n - 1)`, and the comeager set is taken in `(−1, 1)` with its subspace topology. `Solution.lean` imports the proof development and supplies the same theorem. `comparator.json` selects `Erdos1132.nested_unbounded_excess` and the allowed axioms for [Comparator](https://github.com/leanprover/comparator).

`scripts/StatementCheck.lean` proves that the Mathlib definition agrees with the explicit product formula of the Formal Conjectures benchmark and checks both benchmark formulations. It derives the first with one absolute constant `C = 0` and proves equivalence of the second's quotient and frequent-inequality forms. The second question uses Lebesgue measure restricted to `(−1, 1)` and takes the limsup in `EReal` after forming the quotient in `ℝ`. Rows `0` and `1` have zero denominator under Lean's conventions `log 0 = log 1 = 0`. On the tail `n ≥ 2` the quotient is ordinary real division, and the two early values have no effect on the limsup. It preserves the Formal Conjectures Apache-2.0 notice for its benchmark statements. Run it on a built library with `lake env lean scripts/StatementCheck.lean`.

The proof development lives under `Erdos1132/`:

- `Statement.lean` repeats the definition of `Challenge.lean` for the development. `PrefixNodes.lean` finds two retained endpoints of a fixed interval, and `LocalNodeCount.lean` bounds the number of nodes in an interior interval from below. `RowOrder.lean` and `RowGapRanks.lean` order the nodes of nested rows and the endpoints of their gaps.
- `DerivativeJump.lean` states the deposit's derivative jump formula at the nodes. `NearMaximalJumps.lean` uses the weighted energy estimate to show that only a vanishing fraction of nodes have a large jump deficit.
- `NormalFamily.lean`, `SineUniqueness.lean` and `SineRigidity.lean` prove the sine rigidity of entire functions of the prescribed growth. `RescaledGrowth.lean`, `RescaledSlopes.lean`, `RescaledEndpoints.lean`, `GapRigidity.lean`, `ActualGapMass.lean` and `RescaledGaps.lean` apply it to the rescaled interpolants and exclude short gaps at the good nodes.
- `IntervalCutoff.lean` builds the Lipschitz cutoff, `DensityMass.lean` defines the normalized mass of gaps, and `GapMassSum.lean`, `GapDeficit.lean` and `GapStatistics.lean` prove the gap statistics.
- `NestedDensity.lean` compares the local densities of two nested rows. `GapPacking.lean`, `NestedGapCounting.lean`, `GeometricGrowth.lean` and `NestedGapObstruction.lean` count insertions and derive the contradiction with positive density.
- `NestedProof.lean` rules out an eventual critical upper bound on an interior interval, and `Category.lean` gives the Baire category step. `FinalAssembly.lean` combines them into `nested_unbounded_excess_proved`, which `Solution.lean` restates as `nested_unbounded_excess`.
- `SecondQuestion.lean` proves the almost-everywhere bound for prefixes, `nested_sharp_limsup`, from the vendored array theorem.

One vendored library lives under `vendor/`, in its own directory with its upstream license (CC BY 4.0) and a provenance README:

- `vendor/Anonymous1132/` holds 88 modules from the Lean archive `erdos-1132-lean.zip` of Anonymous, *Sharp pointwise bounds for Lebesgue functions*, [version 9](https://doi.org/10.5281/zenodo.22646508) (September 7, 2026), under the module prefix and namespace `Anonymous1132`. They supply the interpolation definitions and the local density, quadrature, Riesz differentiation, interpolant and jump energy estimates used in the additive-excess proof, and the array theorem that `Erdos1132/SecondQuestion.lean` specializes. The archive's `checks/FormalConjecturesBridge.lean` holds the earlier nested Lean results. The copy is ported from Lean 4.33.0 to this toolchain and the module system. `vendor/Anonymous1132/LICENSE` holds the license, and `vendor/Anonymous1132/README.md` records the provenance, the source credit and every change.

Everything outside `vendor/Anonymous1132/`, including the blueprint and the paper, is licensed under Apache 2.0 (`LICENSE`).

`blueprint/nested_nodes.md` states the parallel written proof of the first result, and its Lean proof outline describes the route that the Lean proof follows. The Lean development is the proof of record. `blueprint/sublogarithmic_excess.md` is the prose-only addendum. `paper/` holds the companion paper, Plasma AI, *Pointwise lower bounds for Lebesgue functions of nested nodes* (2026): its source `nested_lebesgue_functions.tex` and the compiled `nested_lebesgue_functions.pdf`.

Every Lean file, the vendored library included, uses the module system: it begins with `module`, imports with `public import`, and exposes its definitions with `@[expose] public section`. The exceptions are eight files of `Erdos1132/` that also import Mathlib modules privately with a plain `import`, three (`IntervalCutoff.lean`, `NearMaximalJumps.lean` and `RescaledSlopes.lean`) that expose their definitions with `@[expose] public noncomputable section` instead, and `scripts/StatementCheck.lean`, which imports privately and exposes nothing. No file imports all of Mathlib.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/` also holds the checks of the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate), unchanged: `check-lean-sources.py` checks the module headers and the 10,000-line limit, `validate-formalization.rb` checks `formalization.yaml`, and `verify-comparator.sh` runs the toolchain's `lake comparator` with its bundled NanoDa and con-ron kernels (it needs Linux and `bwrap`). Palomar registers only NanoDa with `lake comparator` and replays con-ron afterwards as a separate, advisory check.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its intentional `sorry` warning. The proof in `Solution` can also be built directly with `lake build Solution`. The full build also checks the second result in `Erdos1132/SecondQuestion.lean`. Lake runs one `lean` process per worker thread, so cap the thread count to fit the available memory, for example with `LEAN_NUM_THREADS=2 lake build`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-1132,
  author = {{Plasma AI}},
  title = {{Erdős Problem 1132: nested interpolation nodes}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-1132}},
  year = {2026}
}
```
