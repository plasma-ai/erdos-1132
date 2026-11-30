module

public import Anonymous1132.Interpolation
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Retained endpoints in a nested sequence

Two interior nodes retained by all later rows give a fixed interval whose
partition into gaps has no boundary pieces. The row structure `Nodes` and its
interpolation definitions come from the version 9 Lean archive, credited to
Anonymous, and are vendored as `Anonymous1132.Interpolation` under the Creative
Commons Attribution 4.0 International license.
[Version 9 archive](https://doi.org/10.5281/zenodo.22646508)
-/

@[expose] public section

open Anonymous1132 Filter Finset Set

namespace Erdos1132

namespace Nodes

/-- The point set of the row inside a fixed closed interval. -/
noncomputable def pointsIn {n : ℕ} (X : Nodes n) (u v : ℝ) : Finset ℝ := by
  classical
  exact (univ.filter fun i => X.point i ∈ Icc u v).image X.point

theorem card_pointsIn {n : ℕ} (X : Nodes n) (u v : ℝ) :
    (pointsIn X u v).card = (univ.filter fun i => X.point i ∈ Icc u v).card := by
  classical
  exact card_image_of_injective _ X.injective

theorem mem_pointsIn {n : ℕ} (X : Nodes n) {u v x : ℝ} :
    x ∈ pointsIn X u v ↔ x ∈ Icc u v ∧ ∃ i, X.point i = x := by
  classical
  simp only [pointsIn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, hx, rfl⟩

end Nodes

variable (nodes : ℕ → ℝ) (X : (n : ℕ) → Nodes n)
    (hprefix : ∀ n (i : Fin n), (X n).point i = nodes i.val)

include hprefix in
/-- Every point in an earlier prefix remains in every later prefix. -/
theorem monotone_prefix_pointsIn (u v : ℝ) : Monotone fun n => Nodes.pointsIn (X n) u v := by
  intro n m hnm x hx
  obtain ⟨hxI, i, hi⟩ := (Nodes.mem_pointsIn (X n)).mp hx
  exact (Nodes.mem_pointsIn (X m)).mpr ⟨hxI, i.castLE hnm,
    (hprefix m (i.castLE hnm)).trans ((hprefix n i).symm.trans hi)⟩

include hprefix in
/-- Positive lower node density supplies two distinct interior endpoints
which occur in all sufficiently late rows. -/
theorem exists_retained_interval {l r d : ℝ} (hd : 0 < d)
    (hcount : ∀ᶠ n : ℕ in atTop, d * n ≤ (Nodes.pointsIn (X n) l r).card) :
    ∃ u v : ℝ, l ≤ u ∧ u < v ∧ v ≤ r ∧
      ∀ᶠ n : ℕ in atTop, u ∈ Nodes.pointsIn (X n) u v ∧ v ∈ Nodes.pointsIn (X n) u v := by
  have hlarge := (tendsto_natCast_atTop_atTop.const_mul_atTop' hd).eventually_gt_atTop 1
  obtain ⟨n, hc, hn⟩ := (hcount.and hlarge).exists
  have htwo : 1 < (Nodes.pointsIn (X n) l r).card := by exact_mod_cast hn.trans_le hc
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
  have hpair {u v : ℝ} (hu : u ∈ Nodes.pointsIn (X n) l r) (hv : v ∈ Nodes.pointsIn (X n) l r)
      (huv : u < v) : l ≤ u ∧ u < v ∧ v ≤ r ∧
        ∀ᶠ m : ℕ in atTop, u ∈ Nodes.pointsIn (X m) u v ∧ v ∈ Nodes.pointsIn (X m) u v := by
    obtain ⟨huI, hi⟩ := (Nodes.mem_pointsIn (X n)).mp hu
    obtain ⟨hvI, hj⟩ := (Nodes.mem_pointsIn (X n)).mp hv
    refine ⟨huI.1, huv, hvI.2, ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    have hsub := monotone_prefix_pointsIn nodes X hprefix u v hm
    exact ⟨hsub ((Nodes.mem_pointsIn (X n)).mpr ⟨left_mem_Icc.mpr huv.le, hi⟩),
      hsub ((Nodes.mem_pointsIn (X n)).mpr ⟨right_mem_Icc.mpr huv.le, hj⟩)⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, hpair hx hy h⟩
  · exact ⟨y, x, hpair hy hx h⟩

end Erdos1132
