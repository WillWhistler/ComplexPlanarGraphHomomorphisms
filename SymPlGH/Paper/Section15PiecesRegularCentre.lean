module

public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# Central projections acting on the regular algebra

A projection commuting with both regular actions is multiplication by its
value on the unit. This gives a central projection of the algebra itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsBimoduleMaps
open scoped Matrix

/-- Recover the central projection from an operator commuting with both actions. -/
theorem exists_regAlgCentral_of_commuting_proj {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hAdj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    (T : Matrix Λ Λ ℂ) (hT2 : T * T = T) (hTadj : Tᴴ = T)
    (hL : ∀ z, T * leftMulR A z = leftMulR A z * T)
    (hR : ∀ z, T * rightMulR A z = rightMulR A z * T) :
    ∃ r, RegAlgCentral A r ∧ regAlgProd A r r = r ∧ regAlgStar A r = r ∧
      T = rightMulR A r := by
  let r := T *ᵥ A.unit
  have eR : T = rightMulR A r := eq_rightMulR_of_comm A hmu T hL
  have eL : T = leftMulR A r := by
    apply eq_of_mulVec_single
    intro b
    change T *ᵥ Pi.single b 1 = leftMulR A (T *ᵥ A.unit) *ᵥ Pi.single b 1
    rw [← rightMulR_mulVec_eq, Matrix.mulVec_mulVec, ← hR, ← Matrix.mulVec_mulVec,
      rightMulR_mulVec_eq, leftMulR_unit', Matrix.one_mulVec]
  have faithful : Function.Injective (leftMulR A) := by
    have h : Function.LeftInverse (fun M : Matrix Λ Λ ℂ => M *ᵥ A.unit) (leftMulR A) :=
      leftMulR_mulVec_unit A hmu
    exact h.injective
  refine ⟨r, eL.symm.trans eR, faithful ?_, faithful ?_, eR⟩
  · rw [leftMulR_regAlgProd A hA, ← eL, hT2]
  · rw [← hAdj, ← eL, hTadj]

end SymPlGH.Paper.Section15Steps
