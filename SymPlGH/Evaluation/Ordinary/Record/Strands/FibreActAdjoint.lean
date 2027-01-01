module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralVecUnits

/-!
# The adjoints of the multiplications of a letter by vectors of the strand

See Lemma 17.19.

Let `act : N ⊗ X → X` be a unital Frobenius left action of a product `μ` with unit `η`, `act† act = (1 ⊗ act) α
(μ† ⊗ 1)`, and `ν : X ⊗ N → X` a unital Frobenius right action, `ν† ν = (ν ⊗ 1) α⁻¹ (1 ⊗ μ†)`, as matrices. Then
`act†` is the action on the second leg of the cup `μ† η` and `ν†` the action on the first leg (`actL_adjoint_eq_cup`,
`actR_adjoint_eq_cup`), so the adjoint of the multiplication of `X` by a vector is the multiplication by its star
through the cup (`leftMulMat_act_conjTranspose`, `rightMulMat_act_conjTranspose`). For matrix-unit vectors
(`VecUnits`) these are the multiplications by the reversed units (`vecUnits_adjL`, `vecUnits_adjR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N X : Word L} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}

/-- Left vector multiplication through an action is left multiplication. -/
theorem vecL_actFam (act : F.homSpan (.tensor N X) X) {a : Lab} (x : R.Idx N a a → ℂ) (b : Lab) :
    R.vecL (fun a c => R.map act a c) x b = R.leftMulMat act x b := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [vecL_mulVec, leftMulMat_mulVec]
  rfl

/-- Right vector multiplication through an action is right multiplication. -/
theorem vecR_actFam (ν : F.homSpan (.tensor X N) X) {b : Lab} (x : R.Idx N b b → ℂ) (a : Lab) :
    R.vecR (fun a c => R.map ν a c) x a = R.rightMulMat ν x a := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [vecR_mulVec, rightMulMat_mulVec]
  rfl

end RegularFibre

end SymPlGH.Evaluation.Ordinary
