module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosCap
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInsert

/-!
# Reader coordinates and source letters of a rotation in the compressed text
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit

section Ids

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem rotPos_ends : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o = runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
    simp only [PlusCatalogue.idPorts, runSrc, runTgt, rotPos_ends (q :: ps)]

theorem rotPos_idFree : ∀ ps : List (ℕ × Bool), OccFree (Cat.idPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    simp only [PlusCatalogue.idPorts, OccFree, rotPos_idFree (q :: ps), Bool.and_self]

theorem rotPos_capFree : ∀ ps : List (ℕ × Bool), OccFree (Cat.capPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    simp only [PlusCatalogue.capPorts, OccFree, rotPos_idFree, rotPos_capFree (q :: ps), Bool.and_self]

end Ids


end SymPlGH.Paper.Section14Record
