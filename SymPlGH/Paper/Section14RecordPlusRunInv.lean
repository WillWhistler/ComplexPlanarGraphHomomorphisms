module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordPlusRunsInvW
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusRunsFormRuns
public import SymPlGH.Paper.Section14RecordExprsTgtShape

/-!
# The runs of the diagram as an invariant of the moves (Lemmas 14.39 and 14.40)

`PlusInv Cat K r`: the runs of the diagram of the record (`PlusRunInvW`, `Section14RecordPlusRunsWhole`), every
node of its expressions covered by the catalogue (`Record.Covered`), and the maps of the stored forms of the contents
joining their legs as the contents do (`Record.FormsRun`, `Section14RecordPlusRunsFormRuns`). `MoveSpecPlus kind op`: a move keeps `PlusInv` at
a record of the run where its configuration applies and whose expressions have the shape for their targets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The invariant of the expansion along the run**: the runs of the diagram, the nodes covered by the catalogue,
and the runs of the stored forms. -/
structure PlusInv (r : Record) : Prop where
  runs : PlusRunInvW Cat K r
  covered : Record.Covered Cat K r
  forms : Record.FormsRun Cat K r

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the invariant of the expansion**: at a record of the run that keeps `PlusInv` and whose
expressions have the shape for their targets, where the configuration of the move applies, the record that the move
produces keeps `PlusInv`. -/
def MoveSpecPlus (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r → ExprsTgtShape r.exprs → ∀ r', op r d = some r' → PlusInv Cat K r'

end Specs

end SymPlGH.Paper.Section14Record
