module

public import SymPlGH.Evaluation.Frames.CodeStrandReader
public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Structural.FlatAtoms

/-!
# The vacuum block of the code passes every word of colour wires (Lemma 17.6)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

/-- **The passage of the code through a word is natural for its vacuum point.** -/
theorem wordPass_vacuumNatural (W : Word Unit) {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) :
    MatrixPassNatural (unitCarrierPassage (H := Index F.dim W)) (B.wordPass W)
      (Matrix.single a₀ () (1 : ℂ)) := by
  have empty : T.c .empty W = unitCarrierPassage (H := Index F.dim W) := by
    ext ⟨x, u⟩ ⟨v, x'⟩
    rw [Passage.c_empty_left]
    simp [unitCarrierPassage, Matrix.one_apply]
  have phys : MatrixPassNatural (unitCarrierPassage (H := Index F.dim W)) (T.c pair W)
      (B.iota * Matrix.single a₀ () (1 : ℂ)) := by
    unfold MatrixPassNatural
    rw [← empty, B.iota_col, ← h₀]
    exact T.natural_left Kin.point_mem W
  exact matrixPassNatural_cancel B.iota_isometry (B.wordPass_natural W) phys

/-- **The vacuum passes every word literally**: the block of the passage at the vacuum input. -/
theorem wordPass_vacuumBlock (W : Word Unit) {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) (a : Fin B.k) :
    passageBlock (B.wordPass W) a a₀ = if a = a₀ then 1 else 0 :=
  passageBlock_point_of_natural _ _ (B.wordPass_vacuumNatural W h₀) a

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
