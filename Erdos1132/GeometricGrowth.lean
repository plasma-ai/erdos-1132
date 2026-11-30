module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith

/-!
# Growth of node counts in nested rows

Section 5 of the blueprint compares the count in a fixed interval
between rows of sizes `n` and `⌊(1 + ε) * n⌋₊`.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos1132

/-- If the count eventually exceeds a linear lower bound, then on every tail
there is a row from which every later increment has at least any fixed smaller slope. -/
theorem frequently_linear_increment (count : ℕ → ℝ) {c d : ℝ} (hcd : c < d)
    (hdensity : ∀ᶠ n in atTop, d * n ≤ count n) :
    ∃ᶠ (n : ℕ) in atTop, ∀ m ≥ n, c * ((m : ℝ) - n) ≤ count m - count n := by
  -- The excess over the smaller slope tends to infinity and attains a minimum on each tail.
  have hexcess : Tendsto (fun n : ℕ => count n - c * n) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    apply tendsto_atTop_mono' atTop _
      (tendsto_natCast_atTop_atTop.const_mul_atTop' (sub_pos.mpr hcd))
    filter_upwards [hdensity] with n hn
    linarith
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn, hmin⟩ := hexcess.exists_within_forall_le (Set.nonempty_Ici (a := N))
  refine ⟨n, hn, fun m hm => ?_⟩
  have h := hmin m (hn.trans hm)
  linarith

/-- Positive eventual density rules out sublinear increments between rows of
sizes `n` and `⌊(1 + ε) * n⌋₊` for every fixed positive `ε`. -/
theorem not_isLittleO_floor_increment (count : ℕ → ℝ) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hdensity : ∀ᶠ n in atTop, d * n ≤ count n) :
    ¬ (fun n : ℕ => count ⌊(1 + ε) * n⌋₊ - count n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  intro hsmall
  have hinc := frequently_linear_increment count (half_lt_self hd) hdensity
  have hlarge := (tendsto_natCast_atTop_atTop.const_mul_atTop' hε).eventually_ge_atTop 4
  obtain ⟨n, ⟨hrow, hn⟩, hbound⟩ :=
    ((hinc.and_eventually hlarge).and_eventually
      (hsmall.bound (show 0 < d * ε / 4 by positivity))).exists
  have hnext : n ≤ ⌊(1 + ε) * n⌋₊ := Nat.le_floor (by linarith)
  have hgap : ε * n / 2 < (⌊(1 + ε) * n⌋₊ : ℝ) - n := by
    linarith [Nat.sub_one_lt_floor ((1 + ε) * n)]
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_le'] at hbound
  linarith [hbound.1, hrow _ hnext, mul_lt_mul_of_pos_left hgap (half_pos hd)]

end Erdos1132
