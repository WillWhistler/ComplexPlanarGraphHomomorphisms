module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldBank
public import SymPlGH.Problem.Fielded.FieldedCheckerboardCutAgreement

/-!
# Read the exact next root contours from the paid open fold

The fresh decoder slot comes from the entering fringe directory.
The same paid write crops the original hub and splices its next
rotation without renumbering any surviving dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right

attribute [local irreducible] checkerboardOpenFoldBankProgram checkerboardOpenFoldSuccessorProgram
  checkerboardOpenFoldStateProgram foldedWhiteRootLayoutsProgram
  publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (R : ResiduePalette P) (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (R : ResiduePalette P) (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

end SymPlGH.Record
