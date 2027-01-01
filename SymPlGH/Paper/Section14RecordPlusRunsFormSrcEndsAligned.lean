module

public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunBigon

/-!
# The ends of the runs through the source of the aligned map of the bigon (Lemma 14.11, proof of Lemma 14.23)

The aligned form of the bigon (`Record.leafAligned`) has the runs of its map against its node at every record `R`
extending the record of the alignment whose nodes have their expansions (`Record.leafAligned_formAtX`); so the runs of
its map through its source end as `Record.FormSrcEnds` asks (`Record.leafAligned_formSrcEnds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The runs through the source of the aligned map of the bigon end as `Record.FormSrcEnds` asks**, at every
record `R` extending the record of the alignment whose nodes have their expansions, with the runs through the
rotation maps, the runs of the stored form of the bigon, and no shared leaf in the aligned node. -/
theorem Record.leafAligned_formSrcEnds (hinj : Cat.LettersApart) (htr : Cat.TransColour) (r : Record) (d : ℕ)
    (hb : (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length) {R : Record}
    (hR : (r.leafAligned ops d).1.Extends R) (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R)
    (hX : Record.FormAtX Cat K R (r.bigonForm d).map (r.bigonForm d).node)
    (hT : Record.TgtNodesAt K R (r.bigonForm d).node)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r.leafAligned ops d).2.node)) :
    Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map :=
  Record.formSrcEnds_of_formAtX hinj htr hE (Record.leafAligned_formAtX ops r d hb hR hE RA hX hT hsh).1

end SymPlGH.Paper.Section14Record
