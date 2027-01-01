module

public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# The twists of the nodes of a term with lifts

Lemma 14.34 (the list of a reference edge is the product of the lists of
the occurrences below it), read in the labelled frame of Section 14, on the twist
`nodeTwist σ u v ρ = (leftLift σ v ρ)⁻¹ * leftLift σ u ρ` of a node `u → v` at the right lift `ρ`.

* `nodeTwist_comp`: a composite has the product of the twists of its two nodes at the shared right lift
  (Section 14, `d_(gf) = d_g d_f`).
* `nodeTwist_tensor`: a tensor product has the twist of the left arm at its right lift times that of the right arm
  (Section 14, `t_(f₁ ⊗ f₂)(ρ) = t_(f₁)(σ_(V₂)⁻¹ ρ) t_(f₂)(ρ)`).
* `arm_twist`: from the lift of the left word in the left arm of a tensor node to its lift in the input, the twist is
  that of the right arm.
* `nodeTwist_swap`: an adjoint inverts the twist.
* `nodeTwist_eq_one_iff`: a node is untwisted exactly when its two words have the same permutation, at every right
  lift (Section 14, the test `d_f ≠ 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- **The twist of a composite** (Section 14, `d_(gf) = d_g d_f` at the shared right lift). -/
theorem nodeTwist_comp (u v w : List (Fin n)) (ρ : H) :
    nodeTwist σ u w ρ = nodeTwist σ v w ρ * nodeTwist σ u v ρ := by
  simp [nodeTwist, mul_assoc]

/-- **The twist of a tensor product** (Section 14, `t_(f₁ ⊗ f₂)(ρ) = t_(f₁)(σ_(V₂)⁻¹ ρ) t_(f₂)(ρ)`). -/
theorem nodeTwist_tensor (u v u' v' : List (Fin n)) (ρ : H) :
    nodeTwist σ (u ++ u') (v ++ v') ρ = nodeTwist σ u v (leftLift σ v' ρ) * nodeTwist σ u' v' ρ := by
  simp [nodeTwist, leftLift, wordPerm_append, mul_assoc]

/-- **The arm of a tensor node**: from the left lift of `u` in the left arm to its left lift in the input, the
twist is that of the right arm. -/
theorem arm_twist (u v' u' : List (Fin n)) (ρ : H) :
    (leftLift σ u (leftLift σ v' ρ))⁻¹ * leftLift σ (u ++ u') ρ = nodeTwist σ u' v' ρ := by
  simp [nodeTwist, leftLift, wordPerm_append, mul_assoc]

/-- **An adjoint inverts the twist** (Section 14). -/
theorem nodeTwist_swap (u v : List (Fin n)) (ρ : H) :
    nodeTwist σ v u ρ = (nodeTwist σ u v ρ)⁻¹ := by
  simp [nodeTwist]

/-- **A node is untwisted exactly when its two words have the same permutation**, at every right lift (Section 14). -/
theorem nodeTwist_eq_one_iff (u v : List (Fin n)) (ρ : H) :
    nodeTwist σ u v ρ = 1 ↔ wordPerm σ v = wordPerm σ u := by
  rw [nodeTwist_eq]
  constructor
  · intro h
    have h' : wordPerm σ v * (wordPerm σ u)⁻¹ = 1 := by
      have := congrArg (fun z => ρ * z * ρ⁻¹) h
      simpa [mul_assoc] using this
    exact mul_inv_eq_one.mp h'
  · intro h
    simp [h]

end SymPlGH.Evaluation.Odd.Record
