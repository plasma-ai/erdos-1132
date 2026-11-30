module

public import Erdos1132.Statement
public import Anonymous1132.Additive.DerivativeJumps

/-!
# One-sided derivatives at interpolation nodes

The vendored derivative jump formula is the starting identity for the energy
estimate in Section 3 of the blueprint.
-/

@[expose] public section

open Anonymous1132 Set

namespace Erdos1132

/-- At a node, the other cardinal polynomials contribute opposite slopes to
the left and right derivatives of the Lebesgue function. -/
theorem lebesgue_hasDerivWithinAt_node {n : ℕ} (nodes : Fin n → ℝ)
    (hdistinct : Function.Injective nodes) (hbounds : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1)
    (j : Fin n) :
    let d := fun i => (Lagrange.basis Finset.univ nodes i).derivative.eval (nodes j)
    HasDerivWithinAt (lebesgue nodes) (∑ i, if i = j then d i else |d i|)
        (Ioi (nodes j)) (nodes j) ∧
      HasDerivWithinAt (lebesgue nodes) (∑ i, if i = j then d i else -|d i|)
        (Iio (nodes j)) (nodes j) := by
  let row : Nodes n := ⟨nodes, hdistinct, hbounds⟩
  exact ⟨row.lebesgue_hasDerivWithinAt_right j, row.lebesgue_hasDerivWithinAt_left j⟩

/-- The derivative jump is twice the sum of the absolute derivatives of the
other cardinal polynomials at the node. -/
theorem lebesgue_derivative_jump {n : ℕ} (nodes : Fin n → ℝ)
    (hdistinct : Function.Injective nodes) (hbounds : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1)
    (j : Fin n) :
    derivWithin (lebesgue nodes) (Ioi (nodes j)) (nodes j) -
      derivWithin (lebesgue nodes) (Iio (nodes j)) (nodes j) =
        2 * ∑ i ∈ Finset.univ.erase j,
          |(Lagrange.basis Finset.univ nodes i).derivative.eval (nodes j)| :=
  (Nodes.mk nodes hdistinct hbounds).derivativeJump_eq_cardinal_sum j

/-- In terms of the barycentric weights, the contribution of another node
is the absolute weight ratio divided by the distance between the nodes. -/
theorem lebesgue_derivative_jump_eq_weight_sum {n : ℕ} (nodes : Fin n → ℝ)
    (hdistinct : Function.Injective nodes) (hbounds : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1)
    (j : Fin n) :
    let w := Lagrange.nodalWeight Finset.univ nodes
    derivWithin (lebesgue nodes) (Ioi (nodes j)) (nodes j) -
      derivWithin (lebesgue nodes) (Iio (nodes j)) (nodes j) =
        2 * ∑ i ∈ Finset.univ.erase j, |w i| / (|w j| * |nodes j - nodes i|) := by
  let row : Nodes n := ⟨nodes, hdistinct, hbounds⟩
  rw [lebesgue_derivative_jump nodes hdistinct hbounds j]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change |(row.cardinal i).derivative.eval (row.point j)| = _
  rw [row.cardinal_derivative_at_other_node i j (Finset.ne_of_mem_erase hi), abs_div, abs_mul]
  rfl

end Erdos1132
