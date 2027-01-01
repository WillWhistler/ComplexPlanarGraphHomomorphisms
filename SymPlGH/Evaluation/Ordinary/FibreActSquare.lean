module

public import SymPlGH.Evaluation.Ordinary.EdgeOddGen
public import SymPlGH.Evaluation.Ordinary.FibreStarAction

/-!
# The square of a multiplication by an involution through an action unital up to a projection

Lemma 17.27 (for type Q, left and right multiplication by the two odd generators are commuting odd involutions
`l`, `r`), Theorem 17.23 (restriction to the read projections).

Let `act` be a module action of a product `μ` with unit `η` on a word, unital up to a projection `Pr`. The left
multiplication by the unit vector is `Pr` (`leftMulMat_act_unit_proj`), so the left multiplication by an element
squaring to the unit squares to `Pr` (`leftMulMat_sq_proj`); and likewise on the right (`rightMulMat_sq_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)

section Left

variable (act : F.homSpan (.tensor N Y) Y)
  (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
  (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))

include hηP in
/-- **The left multiplication by the unit vector is the projection** through an action unital up to it. -/
theorem leftMulMat_act_unit_proj (a b : Lab) : R.leftMulMat act (R.unitVec η a) b = R.map Pr a b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [leftMulMat_mulVec]
  exact R.leftMul_act_unit_proj (η := η) (act := act) (Pr := Pr) (hηP := hηP) a b _

include hact hηP in
/-- **The left multiplication by an element squaring to the unit squares to the projection.** -/
theorem leftMulMat_sq_proj {a : Lab} (x : R.Idx N a a → ℂ) (hxx : R.leftMul μ x a x = R.unitVec η a) (b : Lab) :
    R.leftMulMat act x b * R.leftMulMat act x b = R.map Pr a b := by
  rw [R.leftMulMat_act_mul μ act hact, hxx, R.leftMulMat_act_unit_proj η Pr act hηP]

end Left

section Right

variable (ν : F.homSpan (.tensor Y N) Y)
  (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
  (hηP : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))

include hηP in
/-- **The right multiplication by the unit vector is the projection** through a right action unital up to it. -/
theorem rightMulMat_act_unit_proj (a b : Lab) : R.rightMulMat ν (R.unitVec η b) a = R.map Pr a b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [rightMulMat_mulVec]
  exact R.rightMul_act_unit_proj (η := η) (ν := ν) (Pr := Pr) (hηP := hηP) a b _

include hν hηP in
/-- **The right multiplication by an element squaring to the unit squares to the projection.** -/
theorem rightMulMat_sq_proj {b : Lab} (x : R.Idx N b b → ℂ) (hxx : R.leftMul μ x b x = R.unitVec η b) (a : Lab) :
    R.rightMulMat ν x a * R.rightMulMat ν x a = R.map Pr a b := by
  rw [R.rightMulMat_act_mul μ ν hν, hxx, R.rightMulMat_act_unit_proj η Pr ν hηP]

end Right

end RegularFibre

end SymPlGH.Evaluation.Ordinary
