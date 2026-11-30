# Anonymous1132 source provenance

The 88 Lean modules in this directory are taken from the Lean archive
[`erdos-1132-lean.zip`](https://zenodo.org/records/22646508/files/erdos-1132-lean.zip)
(MD5 `8cf5a0d2e486f1e6200adfa236ea38c9`) of Anonymous, *Sharp pointwise
bounds for Lebesgue functions*, version 9 (2026-09-07),
[DOI 10.5281/zenodo.22646508](https://doi.org/10.5281/zenodo.22646508).
The archived Lean sources and the adaptations in this directory are
distributed under Creative Commons Attribution 4.0 International, whose full
text is in [LICENSE](LICENSE). This is a modified copy of the archive's
relevant modules, and the changes are listed below.

They are the modules that two proofs need, not the whole archive. The
additive-excess proof has a 74-module import closure and the
almost-everywhere proof has a 30-module import closure. The two proofs share
16 modules. `Erdos1132.PrefixNodes` imports `Anonymous1132.Interpolation`
for the row type and its cardinal polynomials, Lebesgue function, and
barycentric weights. Other modules supply the local density, quadrature,
Riesz differentiation, interpolant, and jump energy estimates used in the
additive-excess proof.

`Anonymous1132.AlmostEverywhere.Main` provides
`Anonymous1132.ae_lebesgue_limsup` for arbitrary triangular arrays. Its
import closure includes the following 14 files.

- `Anonymous1132/AlmostEverywhere/BoundaryEvents.lean`
- `Anonymous1132/AlmostEverywhere/ChangingSets.lean`
- `Anonymous1132/AlmostEverywhere/EnergyComparison.lean`
- `Anonymous1132/AlmostEverywhere/IntervalProbability.lean`
- `Anonymous1132/AlmostEverywhere/LocalLowBound.lean`
- `Anonymous1132/AlmostEverywhere/LowSetEnergy.lean`
- `Anonymous1132/AlmostEverywhere/Main.lean`
- `Anonymous1132/AlmostEverywhere/PoissonLocalization.lean`
- `Anonymous1132/AlmostEverywhere/ProofParameters.lean`
- `Anonymous1132/AlmostEverywhere/RatioEnergy.lean`
- `Anonymous1132/AlmostEverywhere/SetEnergy.lean`
- `Anonymous1132/AlmostEverywhere/SetOverlap.lean`
- `Anonymous1132/AlmostEverywhere/SymmetricEnergy.lean`
- `Anonymous1132/AlmostEverywhere/UniformLowSet.lean`

The version 9 archive's `checks/FormalConjecturesBridge.lean` contains the
earlier nested Lean results using the explicit product formula. Lines
44–62 prove the weaker additive benchmark, and lines 64–81 prove the
almost-everywhere normalized limsup for prefixes. `Erdos1132/SecondQuestion.lean`
derives the latter from the vendored array theorem using its shared
Mathlib definition.

Upstream uses Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. This project pins Lean and
Mathlib `v4.35.0`. The changes are:

- The source paths and local imports use the prefix `Anonymous1132` to
  distinguish the vendored modules from this project's Lean files.
- The namespace `Erdos1132` is renamed `Anonymous1132`, with
  `Anonymous1132.Nodes` and `Anonymous1132.AtomicProbability`, to
  distinguish the vendored declarations from this project's.
- `Shared/KernelOperator.lean` imports Mathlib's Haar measure uniqueness
  module for invariance under negation.
- `Additive/PoissonPotential.lean` imports Mathlib's group integral module
  for translation invariance.
- For Mathlib 4.35.0, `Additive/PoissonLog.lean` imports the renamed
  integral module.
- `Additive/EquispacedInterpolation.lean` and
  `Additive/PotentialNormalization.lean` use `Finset.prod_le_prod₀` for
  products of nonnegative real factors.
- `Additive/LargeJumps.lean` includes `eventually_weighted_jump_deficit`, an
  adaptation of the weighted-deficit argument in the upstream
  `eventually_many_large_jumps`. It is distributed under the same Creative
  Commons Attribution 4.0 International license as the rest of this library.

All 88 modules also use the module system: each begins with `module`,
imports with `public import`, and exposes its definitions with
`@[expose] public section`.
