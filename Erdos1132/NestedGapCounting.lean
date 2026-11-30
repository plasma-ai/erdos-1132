module

public import Erdos1132.GapPacking
public import Erdos1132.RowOrder
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Counting nodes in a refinement of a sorted row

Choose two retained nodes as the endpoints of the interval. Their consecutive
gaps in the old row subdivide into consecutive gaps of the new row. Thus each
insertion contributes exactly one to the difference of the two gap counts.
-/

@[expose] public section

open Finset

namespace Erdos1132

/-- The half-open index intervals between consecutive retained ranks partition
the new gaps. Both physical lengths and primitive differences telescope on
each index interval. -/
private theorem ordered_refinement_bound {k l : ℕ} (rank : ℕ → ℕ)
    (hrank : StrictMonoOn rank (Set.Iic k)) (hzero : rank 0 = 0) (hlast : rank k = l)
    (x U V : ℕ → ℝ) (hx : ∀ j < l, x j ≤ x (j + 1)) (hV : ∀ j < l, V j ≤ V (j + 1))
    (hcompare : ∀ i < k, V (rank (i + 1)) - V (rank i) ≤ 5 / 4 * (U (i + 1) - U i))
    {minLength : ℝ} (hmin : 0 < minLength)
    (hacceptable : ∀ j < l, 9 / 10 ≤ V (j + 1) - V j → minLength ≤ x (j + 1) - x j) :
    let bad := (range l).filter fun j => V (j + 1) - V j < 9 / 10
    let long := (range k).filter fun i => 11 / 10 < U (i + 1) - U i
    ((l - k : ℕ) : ℝ) ≤ (bad.card : ℝ) + long.card +
      (∑ i ∈ long, (x (rank (i + 1)) - x (rank i))) / minLength := by
  classical
  intro bad long
  let gaps i := Ico (rank i) (rank (i + 1))
  let added i := (gaps i).card - 1
  let step (f : ℕ → ℝ) (j : ℕ) := if j < l then f (j + 1) - f j else 0
  have hinc (i) (hi : i < k) : rank i < rank (i + 1) :=
    hrank (Nat.le_of_lt hi) (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)
  have hdisjoint : ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint gaps := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨hzi₁, hzi₂⟩ := mem_Ico.mp hzi
    obtain ⟨hzj₁, hzj₂⟩ := mem_Ico.mp hzj
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (hrank.monotoneOn (Nat.succ_le_of_lt hi') hj'.le h))
        (hzj₁.trans_lt hzi₂)
    · exact (not_lt_of_ge (hrank.monotoneOn (Nat.succ_le_of_lt hj') hi'.le h))
        (hzi₁.trans_lt hzj₂)
  have hcover (i) (hi : i ≤ k) : (range i).biUnion gaps = Ico (rank 0) (rank i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [range_add_one, biUnion_insert, ih (Nat.le_of_succ_le hi), union_comm]
      exact Ico_union_Ico_eq_Ico (hrank.monotoneOn (Nat.zero_le k) (Nat.le_of_succ_le hi)
        (Nat.zero_le i)) (hinc _ hi).le
  have hall : (range k).biUnion gaps = range l := by simpa [hzero, hlast] using hcover k le_rfl
  have hgap (i) (hi : i ∈ range k) : added i + 1 = (gaps i).card := by
    have := hinc i (mem_range.mp hi)
    simp [added, gaps, Nat.card_Ico]
    omega
  have hcount : ∑ i ∈ range k, added i = l - k := by
    have h : (∑ i ∈ range k, added i) + k = l := by
      calc
        _ = ∑ i ∈ range k, (added i + 1) := by simp [sum_add_distrib]
        _ = ∑ i ∈ range k, (gaps i).card := sum_congr rfl hgap
        _ = l := by rw [← card_biUnion hdisjoint, hall, card_range]
    omega
  have htel (f : ℕ → ℝ) (i) (hi : i ∈ range k) :
      ∑ j ∈ gaps i, step f j = f (rank (i + 1)) - f (rank i) := by
    calc
      _ = ∑ j ∈ gaps i, (f (j + 1) - f j) := by
        apply sum_congr rfl
        intro j hj
        have h := mem_biUnion.mpr ⟨i, hi, hj⟩
        rw [hall, mem_range] at h
        simp [step, h]
      _ = _ := sum_Ico_sub f (hinc _ (mem_range.mp hi)).le
  have hnonneg (f : ℕ → ℝ) (hf : ∀ j < l, f j ≤ f (j + 1)) (j) : 0 ≤ step f j := by
    by_cases hj : j < l <;> simp [step, hj, hf]
  have hpack := gap_packing_bound (range k) long (filter_subset _ _) gaps hdisjoint
    added (step V) (step x) (show (0 : ℝ) < 9 / 10 by norm_num) hmin
    (hnonneg _ hV) (hnonneg _ hx) (fun j hj => by
      by_cases h : j < l
      · simpa [step, h] using hacceptable j h (by simpa [step, h] using hj)
      · norm_num [step, h] at hj)
    (fun i hi hlong => by
      have hu : U (i + 1) - U i ≤ 11 / 10 := by simpa [long, hi] using hlong
      refine ⟨(hgap i hi).le, ?_⟩
      rw [htel _ _ hi]
      linarith [hcompare i (mem_range.mp hi)])
    (fun i hi => by have := hgap i (filter_subset _ _ hi); omega)
  have hbad : ((range l).filter fun j => step V j < 9 / 10) = bad := by
    ext j
    by_cases h : j < l <;> simp [bad, step, h]
  have hd : (long : Set ℕ).PairwiseDisjoint gaps := fun _ hi _ hj hij =>
    hdisjoint (filter_subset _ _ hi) (filter_subset _ _ hj) hij
  have hlength : ∑ j ∈ long.biUnion gaps, step x j = ∑ i ∈ long, (x (rank (i + 1)) - x (rank i)) := by
    rw [sum_biUnion hd]
    exact sum_congr rfl fun i hi => htel x i (filter_subset _ _ hi)
  rwa [hcount, hall, hbad, hlength] at hpack

/-- Change of a primitive across a consecutive pair of sorted nodes.
Taking `F = id` gives the physical length of the gap. -/
noncomputable def rowGap (s : Finset ℝ) (F : ℝ → ℝ) (i : ℕ) : ℝ :=
  F (rowVertex s (i + 1)) - F (rowVertex s i)

/-- Gap indices below the lower normalized mass threshold. -/
noncomputable def shortMassGaps (s : Finset ℝ) (F : ℝ → ℝ) : Finset ℕ :=
  (range (s.card - 1)).filter fun i => rowGap s F i < 9 / 10

/-- Gap indices above the upper normalized mass threshold. -/
noncomputable def longMassGaps (s : Finset ℝ) (F : ℝ → ℝ) : Finset ℕ :=
  (range (s.card - 1)).filter fun i => 11 / 10 < rowGap s F i

/-- For nested finite rows with common endpoints, bound the number of new
nodes by the count of subthreshold new gaps, the count of long old gaps, and
the total length of those old gaps divided by the minimum acceptable length. -/
theorem nested_gap_count_bound (s t : Finset ℝ) (F G : ℝ → ℝ) {u v minLength : ℝ}
    (hst : s ⊆ t) (hu : u ∈ s) (hv : v ∈ s)
    (ht : ∀ x ∈ t, x ∈ Set.Icc u v) (hG : MonotoneOn G (Set.Icc u v))
    (hcompare : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, x ≤ y →
      G y - G x ≤ 5 / 4 * (F y - F x))
    (hmin : 0 < minLength)
    (hacceptable : ∀ j < t.card - 1, 9 / 10 ≤ rowGap t G j → minLength ≤ rowGap t id j) :
    ((t.card - s.card : ℕ) : ℝ) ≤ ((shortMassGaps t G).card : ℝ) + (longMassGaps s F).card +
      (∑ i ∈ longMassGaps s F, rowGap s id i) / minLength := by
  classical
  obtain ⟨rank, hzero, hlast, hmono, hnode⟩ := exists_row_refinement hst hu hv ht
  have hs : 0 < s.card := card_pos.mpr ⟨u, hu⟩
  have hst' : s.card ≤ t.card := card_le_card hst
  have hrow {i} (hi : i < t.card) := ht _ (rowVertex_mem hi)
  have hxy (i) (hi : i < t.card - 1) : rowVertex t i ≤ rowVertex t (i + 1) :=
    (rowVertex_strictMonoOn t (by change i < t.card; omega)
      (by change i + 1 < t.card; omega) (Nat.lt_succ_self i)).le
  have hpack := ordered_refinement_bound rank
    (hmono.mono (show Set.Iic (s.card - 1) ⊆ Set.Iio s.card from
      fun i hi => by change i ≤ _ at hi; change i < _; omega)) hzero hlast
    (rowVertex t) (F ∘ rowVertex s) (G ∘ rowVertex t) hxy
    (fun j hj => hG (hrow (by omega)) (hrow (by omega)) (hxy j hj))
    (fun i hi => by
      have hi₀ : i < s.card := by omega
      have hi₁ : i + 1 < s.card := by omega
      have hx := hnode i hi₀
      have hy := hnode (i + 1) hi₁
      simp only [Function.comp_apply, hx.2, hy.2]
      exact hcompare _ (ht _ (hst (rowVertex_mem hi₀))) _ (ht _ (hst (rowVertex_mem hi₁)))
        (rowVertex_strictMonoOn s hi₀ hi₁ (Nat.lt_succ_self i)).le)
    hmin hacceptable
  have hlength : ∑ i ∈ longMassGaps s F, (rowVertex t (rank (i + 1)) - rowVertex t (rank i)) =
      ∑ i ∈ longMassGaps s F, rowGap s id i := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp (filter_subset _ _ hi)
    rw [(hnode i (by omega)).2, (hnode (i + 1) (by omega)).2]
    rfl
  change (((t.card - 1) - (s.card - 1) : ℕ) : ℝ) ≤ ((shortMassGaps t G).card : ℝ) +
    (longMassGaps s F).card +
      (∑ i ∈ longMassGaps s F, (rowVertex t (rank (i + 1)) - rowVertex t (rank i))) / minLength at hpack
  rwa [show t.card - 1 - (s.card - 1) = t.card - s.card by omega, hlength] at hpack

end Erdos1132
