module

public import Erdos1132.PrefixNodes
public import Erdos1132.RowOrder

/-!
# Row indices of the endpoints of sorted gaps

A gap between consecutive vertices in an interval has consecutive endpoints
in the full row as well. Each gap whose left endpoint is exceptional charges a
distinct exceptional node.
-/

@[expose] public section

open Anonymous1132 Finset Set

namespace Erdos1132

/-- Ranks of gaps whose left endpoint belongs to the selected node indices. -/
noncomputable def badGapRanks {n : ℕ} (X : Nodes n) (u v : ℝ) (B : Finset (Fin n)) :
    Finset ℕ := by
  classical
  let s := Nodes.pointsIn X u v
  exact (range (s.card - 1)).filter fun i => ∃ k ∈ B, X.point k = rowVertex s i

theorem mem_badGapRanks {n : ℕ} {X : Nodes n} {u v : ℝ} {B : Finset (Fin n)} {i : ℕ} :
    i ∈ badGapRanks X u v B ↔
      i < (Nodes.pointsIn X u v).card - 1 ∧
        ∃ k ∈ B, X.point k = rowVertex (Nodes.pointsIn X u v) i := by
  classical
  simp [badGapRanks]

theorem card_badGapRanks_le {n : ℕ} (X : Nodes n) (u v : ℝ) (B : Finset (Fin n)) :
    (badGapRanks X u v B).card ≤ B.card := by
  classical
  let s := Nodes.pointsIn X u v
  calc
    (badGapRanks X u v B).card ≤ (B.image X.point).card := by
      apply card_le_card_of_injOn (rowVertex s)
      · intro i hi
        exact mem_image.mpr (mem_badGapRanks.mp hi).2
      · apply (rowVertex_strictMonoOn s).injOn.mono
        intro i hi
        exact lt_of_lt_of_le (mem_badGapRanks.mp hi).1 (Nat.sub_le _ _)
    _ ≤ B.card := card_image_le

/-- Consecutive vertices inside the interval are full row nodes with no other
node strictly between them. -/
theorem exists_indices_rowGap {n : ℕ} (X : Nodes n) {u v : ℝ} {i : ℕ}
    (hi : i < (Nodes.pointsIn X u v).card - 1) :
    ∃ k l : Fin n, X.point k = rowVertex (Nodes.pointsIn X u v) i ∧
      X.point l = rowVertex (Nodes.pointsIn X u v) (i + 1) ∧ X.point k < X.point l ∧
      ∀ j : Fin n, X.point j ∉ Ioo (X.point k) (X.point l) := by
  let s := Nodes.pointsIn X u v
  have hleft : i < s.card := lt_of_lt_of_le hi (Nat.sub_le _ _)
  have hright : i + 1 < s.card := by change i < s.card - 1 at hi; omega
  obtain ⟨hleftI, k, hk⟩ := (Nodes.mem_pointsIn X).mp (rowVertex_mem hleft)
  obtain ⟨hrightI, l, hl⟩ := (Nodes.mem_pointsIn X).mp (rowVertex_mem hright)
  refine ⟨k, l, hk, hl, ?_, ?_⟩
  · rw [hk, hl]
    exact rowVertex_strictMonoOn s hleft hright (Nat.lt_succ_self _)
  · intro j hj
    rw [hk, hl] at hj
    have hmem := (Nodes.mem_pointsIn X).mpr
      ⟨⟨hleftI.1.trans hj.1.le, hj.2.le.trans hrightI.2⟩, j, rfl⟩
    exact not_mem_Ioo_rowVertex_succ hright hmem hj

end Erdos1132
