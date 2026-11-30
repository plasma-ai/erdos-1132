module

public import Erdos1132.ActualGapMass
public import Erdos1132.RescaledEndpoints
public import Erdos1132.RescaledGrowth
public import Erdos1132.RescaledSlopes
public import Erdos1132.SineRigidity
public import Anonymous1132.Additive.InterpolantPieces

/-!
# Integrated mass of gaps at good nodes

On a sequence of short gaps the normalized interpolation polynomials have
equal endpoint values. Their derivatives at the left endpoint tend to one.
The sine limit rules out this combination on any interval shorter than π.
-/

@[expose] public section

open Anonymous1132 Filter Metric Polynomial Real Set
open scoped Topology

namespace Erdos1132

/-- In a row with a local critical cap, every sufficiently late gap with a
nondeficient left endpoint has integrated mass at least `1 - δ`. -/
theorem eventually_good_gap_mass (X : ∀ n, Nodes n) {a b l r c δ : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Fin n,
      (X n).point i ∈ Icc l r → (X n).point j ∈ Icc l r →
      (X n).point i < (X n).point j →
      (∀ k, (X n).point k ∉ Ioo ((X n).point i) ((X n).point j)) →
      i ∉ deficientJumpNodes (X n) a b l r c →
      1 - δ ≤ Nodes.densityMass (X n) a b l ((X n).point j) -
        Nodes.densityMass (X n) a b l ((X n).point i) := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose m hmk i j hleft hright hxy hgap hgood hsmall using h
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
  let x (k : ℕ) := (X (m k)).point (i k)
  let y (k : ℕ) := (X (m k)).point (j k)
  let ω (k : ℕ) := localFrequency (X (m k)) a b (x k)
  let M (k : ℕ) := logarithmicLevel (2/π) c (m k) * exp (localRectangleLoss a b (m k))
  choose v hv hpiece using fun k => (X (m k)).exists_interpolant_piece (hxy k) (hgap k)
  let p (k : ℕ) := (X (m k)).interpolant (v k)
  let F (k : ℕ) := rescaledPolynomial (p k) (x k) (ω k) (M k)
  have hx (k : ℕ) : (p k).eval (x k) = 1 :=
    (hpiece k _ (left_mem_Icc.mpr (hxy k).le)).trans ((X (m k)).lebesgue_at_node (i k))
  have hy (k : ℕ) : (p k).eval (y k) = 1 :=
    (hpiece k _ (right_mem_Icc.mpr (hxy k).le)).trans ((X (m k)).lebesgue_at_node (j k))
  let d := min (l-a) (b-r) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb))
  have hI' : Icc l r ⊆ Icc (a+2*d) (b-2*d) := by
    rintro t ⟨ht, ht'⟩
    dsimp [d]
    constructor <;> linarith [min_le_left (l-a) (b-r), min_le_right (l-a) (b-r)]
  have hgrowth (R : ℝ) : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖F k z‖ ≤ exp |z.im| := by
    filter_upwards [hm.eventually (eventually_rescaled_interpolant_growth X
      (hal.trans (hlr.trans hrb)) hI hd (by positivity) hcap R)] with k hk
    exact hk (x k) (hI' (hleft k)) (v k) (hv k)
  have hzero := tendsto_rescaledPolynomial_zero hm p x ω a b c (.of_forall hx)
  have hderiv := tendsto_rescaled_interpolant_deriv X hI hal hlr hrb hcap hm i
    (.of_forall hleft) (.of_forall hgood) v
    (.of_forall fun k => (X (m k)).piece_derivative_right (hxy k) (hpiece k))
  have hT : 0 < π * (1 - δ/2) := mul_pos pi_pos (by linarith)
  have hTπ : π * (1 - δ/2) < π := mul_lt_of_lt_one_right pi_pos (by linarith)
  have hsep := eventually_re_lt_of_normalized_rows
    (F := F) (fun k => rescaledPolynomial_differentiable _ _ _ _)
    hgrowth hzero hderiv hT hTπ
  have hshort := hm.eventually (eventually_rescaled_gap_of_small_mass X hI hal hlr hrb hcap hδ)
  obtain ⟨k, hk, hs⟩ := (hsep.and hshort).exists
  have ht := hs (x k) (y k) (hleft k).1 (hxy k) (hright k).2 (hsmall k)
  have hω : 0 < ω k := pos_of_mul_pos_left ht.1 (sub_nonneg.mpr (hxy k).le)
  exact (hk _ ht).ne (rescaledPolynomial_endpoint_re_eq (p k) (x k) (y k) (M k) hω (hx k) (hy k))

end Erdos1132
