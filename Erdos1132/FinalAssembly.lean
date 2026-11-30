module

public import Erdos1132.Category
public import Erdos1132.DerivativeJump
public import Erdos1132.NestedProof
public import Erdos1132.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Assembly of Erdős Problem 1132: nested interpolation nodes

At the critical coefficient, the nested proof reduces to ruling out a uniform
additive bound on a single interior interval via `not_eventually_bounded_prefix`.
-/

@[expose] public section

open Filter Set

namespace Erdos1132

/-- Each fixed row has a continuous Lebesgue function. -/
theorem continuous_lebesgue {n : ℕ} (nodes : Fin n → ℝ) : Continuous (lebesgue nodes) :=
  continuous_finsetSum _ fun i _ => (Lagrange.basis Finset.univ nodes i).continuous.abs

/-- The nested target is equivalent to exceeding every integer threshold
somewhere in each closed interior interval on every tail. -/
theorem nested_unbounded_excess_iff_interval (nodes : ℕ → ℝ) :
    (∀ᶠ x in residual (Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      M < lebesgue (fun i : Fin n => nodes i.val) x.val - 2 / Real.pi * Real.log n) ↔
    ∀ a b : ℝ, -1 < a → a < b → b < 1 → ∀ M N : ℕ, ∃ x ∈ Icc a b, ∃ n ≥ N,
      2 / Real.pi * Real.log n + M < lebesgue (fun i : Fin n => nodes i.val) x := by
  let g (n : ℕ) (x : ℝ) := lebesgue (fun i : Fin n => nodes i.val) x - 2 / Real.pi * Real.log n
  constructor
  · intro h a b ha hab hb M N
    have : BaireSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.baireSpace
    have hd : Dense {x : Ioo (-1 : ℝ) 1 | ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < g n x.val} :=
      dense_of_mem_residual h
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
    have hne : (Subtype.val ⁻¹' Ioo a b : Set (Ioo (-1 : ℝ) 1)).Nonempty :=
      ⟨⟨y, ha.trans hy.1, hy.2.trans hb⟩, hy⟩
    obtain ⟨x, hx, hxg⟩ := hd.inter_open_nonempty _ (isOpen_Ioo.preimage continuous_subtype_val) hne
    obtain ⟨n, hn, hlarge⟩ := hxg M N
    exact ⟨x.val, Ioo_subset_Icc_self hx, n, hn, lt_sub_iff_add_lt'.mp hlarge⟩
  · intro h
    apply residual_unbounded_of_interval g
    · exact fun n => (continuous_lebesgue _).sub continuous_const
    · intro a b ha hab hb M N
      obtain ⟨x, hx, n, hn, hlarge⟩ := h a b ha hab hb M N
      exact ⟨x, hx, n, hn, lt_sub_iff_add_lt'.mpr hlarge⟩

/-- The comeager conclusion gives a single point where the original strict
threshold with absolute constant zero is exceeded infinitely often. -/
theorem exists_frequently_above_log_of_residual (nodes : ℕ → ℝ)
    (h : ∀ᶠ x in residual (Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      M < lebesgue (fun i : Fin n => nodes i.val) x.val - 2 / Real.pi * Real.log n) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, ∃ᶠ (n : ℕ) in atTop,
      2 / Real.pi * Real.log n < lebesgue (fun i : Fin n => nodes i.val) x := by
  have : BaireSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.baireSpace
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  obtain ⟨x, hx⟩ := (dense_of_mem_residual h).nonempty
  refine ⟨x.val, x.property, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hn, hlarge⟩ := hx 0 N
  exact ⟨n, hn, sub_pos.mp hlarge⟩

/-- On a comeager subset of the open interval, the excess over `(2/π) log n`
is unbounded along every tail of the nested rows. -/
theorem nested_unbounded_excess_proved (nodes : ℕ → ℝ) (hdistinct : Function.Injective nodes)
    (hbounds : ∀ i, nodes i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᶠ x in residual (Set.Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      M < lebesgue (fun i : Fin n => nodes i.val) x.val - 2 / Real.pi * Real.log n := by
  apply (nested_unbounded_excess_iff_interval nodes).mpr
  intro a b ha hab hb M N
  let X (n : ℕ) : Anonymous1132.Nodes n :=
    ⟨fun i => nodes i.val, hdistinct.comp Fin.val_injective, fun i => hbounds i.val⟩
  by_contra! hlow
  apply not_eventually_bounded_prefix nodes X (fun _ _ => rfl) hab
    (Icc_subset_Icc ha.le hb.le) (C := M)
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  exact hlow x hx n hn

/-- The first question in the sequence formulation holds with absolute constant zero. -/
theorem exists_frequently_above_log (nodes : ℕ → ℝ) (hdistinct : Function.Injective nodes)
    (hbounds : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, ∃ᶠ (n : ℕ) in atTop,
      2 / Real.pi * Real.log n < lebesgue (fun i : Fin n => nodes i.val) x :=
  exists_frequently_above_log_of_residual nodes
    (nested_unbounded_excess_proved nodes hdistinct hbounds)

end Erdos1132
