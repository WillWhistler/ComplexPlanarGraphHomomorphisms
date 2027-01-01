module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRuns

/-!
# The codes of the maps of the stored forms, and their target items

Two facts on the stored forms of the contents that the runs of the stored forms do not give, needed where forms are
combined (the juxtaposition of the merge, Lemma 14.23, `Boxes`) and rotated (`A rotation, and the stored forms`):

* the markers of the maps of two distinct stored forms of contents carry distinct codes (`Record.MapCodesDisjoint`);
* the target items of the map of a stored form of a content are items of nodes of the program
  (`Record.MapTgtNodes`): a rotated part of a target is a list of ports of nodes.

`Record.FormCodesInv` is the two together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- A stored form of a content: its node is the content of a face. -/
def Record.FormOfContent (r : Record) (fm : BVForm) : Prop :=
  fm ∈ r.forms ∧ ∃ f < r.faces.length, Record.faceContent r f = fm.node

/-- **The markers of the maps of two distinct stored forms of contents carry distinct codes.** -/
def Record.MapCodesDisjoint (r : Record) : Prop :=
  ∀ fm fm', Record.FormOfContent r fm → Record.FormOfContent r fm' → fm.map ≠ fm'.map →
    ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ e' ∈ markers (Record.nodeTagged Cat K r fm'.map),
      e.2.1 ≠ e'.2.1

/-- **The target items of the map of a stored form of a content are items of nodes of the program.** -/
def Record.MapTgtNodes (r : Record) : Prop :=
  ∀ fm, Record.FormOfContent r fm → ∀ src tgt, r.exprLegs K fm.map = some (src, tgt) →
    ∀ it ∈ tgt, itemIsNode r.program it = true

/-- **The codes and the target items of the maps of the stored forms** (see the head of the file). -/
structure Record.FormCodesInv (r : Record) : Prop where
  mapCodes : Record.MapCodesDisjoint Cat K r
  tgtNodes : Record.MapTgtNodes K r

end SymPlGH.Paper.Section14Record
