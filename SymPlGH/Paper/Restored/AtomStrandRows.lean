module

public import SymPlGH.Evaluation.Frames.CodeStrandReader
public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Structural.FlatAtoms

/-!
# The vacuum atom of the code family (Lemma 17.6)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Atoms

open CodeOpeningCoordinates CodeOpeningCoordinates.CopyCoordinates SymPlGH.Evaluation.Parity

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
  (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T)

/-- The point of the vacuum atom in the copy coordinates. -/
def atomVac : Fin (atomCopyCoordinates D C T laws).k := Fintype.equivFin C.A C.vac

end Atoms

end SymPlGH.Evaluation.Frames
