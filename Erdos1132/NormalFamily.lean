module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Linarith

/-!
# Compactness of locally bounded entire functions

Cauchy's derivative estimate gives equicontinuity on each disk. Arzelà-Ascoli
then gives a subsequence that converges uniformly on compact sets.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Erdos1132

/-- A sequence of entire functions that is eventually bounded on each disk
has a locally uniformly convergent subsequence. -/
theorem exists_locallyUniformly_convergent_subseq (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, Differentiable ℂ (F n))
    (hbound : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ TendstoLocallyUniformly (fun n => F (φ n)) f atTop := by
  -- Enlarge each disk bound to include the finitely many initial functions.
  have hall (R : ℝ) : ∃ C > (0 : ℝ), ∀ n z, z ∈ closedBall (0 : ℂ) R → ‖F n z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound R
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    have hfinite : BddAbove (⋃ n ∈ Iio N, (fun z => ‖F n z‖) '' closedBall (0 : ℂ) R) :=
      (finite_Iio N).bddAbove_biUnion.mpr fun n _ =>
        (isCompact_closedBall _ _).bddAbove_image (hF n).continuous.norm.continuousOn
    obtain ⟨B, hB⟩ := hfinite
    refine ⟨max 1 (max B C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n z hz => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact (hB (mem_iUnion₂.mpr ⟨n, hn, mem_image_of_mem _ hz⟩)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hN n hn z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have heq : Equicontinuous F := by
    intro x
    obtain ⟨C, hC, hb⟩ := hall (‖x‖ + 2)
    -- Cauchy's estimate on unit circles bounds the derivative on this unit disk.
    have hd (n : ℕ) (u : ℂ) (hu : u ∈ closedBall x 1) : ‖deriv (F n) u‖ ≤ C := by
      have hball : closedBall u 1 ⊆ closedBall (0 : ℂ) (‖x‖ + 2) := by
        apply closedBall_subset_closedBall'
        rw [dist_zero_right]
        linarith [norm_le_of_mem_closedBall hu]
      simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
        (hF n).diffContOnCl (fun z hz => hb n z (hball (sphere_subset_closedBall hz)))
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun y hy n => ?_⟩
    have hy1 : y ∈ closedBall x 1 := (lt_min_iff.mp hy).1.le
    have h := (convex_closedBall x 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hF n z) (hd n) (mem_closedBall_self zero_le_one) hy1
    rw [dist_comm (F n x), dist_eq_norm]
    apply h.trans_lt
    rw [← dist_eq_norm, mul_comm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hy).2
  let G (n : ℕ) : C(ℂ, ℂ) := ⟨F n, (hF n).continuous⟩
  have hc : IsCompact (closure (range G)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set ℂ | IsCompact K})
      (F := (DFunLike.coe : C(ℂ, ℂ) → ℂ → ℂ)) (fun _ hK => hK)
    · refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
      change IsClosed (range (ContinuousMap.toUniformOnFunIsCompact (α := ℂ) (β := ℂ)))
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
    · intro K _
      apply Equicontinuous.equicontinuousOn
      convert heq.comp (fun i : range G => i.property.choose) using 1
      funext i z
      exact (congrArg (fun g : C(ℂ, ℂ) => g z) i.property.choose_spec).symm
    · intro K _ x _
      obtain ⟨C, _, hC⟩ := hall ‖x‖
      refine ⟨closedBall 0 C, isCompact_closedBall _ _, ?_⟩
      rintro f ⟨n, rfl⟩
      simpa [G, mem_closedBall, dist_zero_right] using hC n x (by simp [mem_closedBall])
  obtain ⟨f, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, f, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

end Erdos1132
