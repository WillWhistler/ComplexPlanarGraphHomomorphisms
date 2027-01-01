module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunStages
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordPlusRunsFormShared
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlusCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes

/-!
# The stored forms of the contents before the move, on a later record (Lemma 14.11, proof of Lemma 14.23)

The runs of the stored form of the content of a face of a record `r` of the run pass to every record `R` whose
program and expressions extend those of `r`, when no leaf shared in `R` only occurs in the content
(`Record.faceForm_formAtX`). On the record `R.readAll`, which has the program and the expressions of `R` and one face
reading every node of the program, no leaf is shared (`Record.readAll_notShared`): there the condition is empty, and
no shared leaf occurs in any node. The aligned form of the bigon (`Record.leafAligned`) then has the runs of its map
against its node (`Record.leafAligned_formAtX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## A record in which every node is read -/

/-- **The record with one face reading every node of its program**, the program, the expressions and the rest
kept. -/
def Record.readAll (r : Record) : Record :=
  { r with faces := [([], [(List.range r.program.length).map fun q => (⟨0, none, q⟩ : RItem)], 0)] }

@[simp] theorem Record.readAll_program (r : Record) : r.readAll.program = r.program := rfl
@[simp] theorem Record.readAll_exprs (r : Record) : r.readAll.exprs = r.exprs := rfl

/-- **No leaf of the record reading every node is shared.** -/
theorem Record.readAll_notShared (r : Record) (q : ℕ) : ¬ Record.SharedLeaf K r.readAll q := by
  rintro ⟨⟨c, o, hco, -, -⟩, hit⟩
  have hq : q < r.program.length := by
    by_contra hn
    rw [Record.readAll_program, List.getD_eq_default _ _ (by omega)] at hco
    cases hco
  refine hit q ?_ (ProgReach.refl q)
  unfold Record.itemNodes
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rw [Record.allItems_eq]
  simp only [Record.readAll, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_cons,
    List.flatten_nil, List.map_map]
  exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩

theorem Record.extends_readAll {s R : Record} (h : s.Extends R) : s.Extends R.readAll := ⟨h.program, h.exprs⟩

/-- **No shared leaf occurs in any node of the record reading every node.** -/
theorem Record.readAll_noShOcc (R : Record) (c : CExpr P.R.signature) : Record.NoShOcc Cat K R.readAll c :=
  fun q hq => absurd hq (Record.readAll_notShared R q)

/-! ## The stored form of the content of a face -/

section Face

variable (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
include htr hCat hNew hK

/-- **The stored form of the content of a face on a later record**: the runs of its map against its node, the
target items of the node nodes of the program, and the codes of its map distinct and those of `r`. -/
theorem Record.faceForm_formAtX {letters : List ℕ} {Kt : OpenKit} {r R : Record} (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hT : ExprsTgtShape r.exprs) (hP : PlusInv Cat K r) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {fm : BVForm} (hfm : fm ∈ r.forms) {f : ℕ} (hf : f < r.faces.length) (hc : Record.faceContent r f = fm.node)
    (hno' : ∀ q, Record.SharedLeaf K R q → ¬ Record.SharedLeaf K { r with program := R.program } q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram R.program) (Record.nodeTagged Cat K R fm.node) (Cat.flatAddr R.program q) p x) :
    Record.FormAtX Cat K R fm.map fm.node ∧ Record.TgtNodesAt K R fm.node ∧
      (codesAt (Record.nodeTagged Cat K R fm.map) 0).Nodup ∧
      codesAt (Record.nodeTagged Cat K R fm.map) 0 = codesAt (Record.nodeTagged Cat K r fm.map) 0 := by
  have hFsl := ((formsSound_iff K Kt r).mp hF).1
  obtain ⟨hnl, hml, -⟩ := hFsl fm hfm
  obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems fm hfm
  have hlegs : ∀ j < r.exprs.length, R.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) j hj
  obtain ⟨b, fw, bb, bf, nm, nc, H⟩ := hP.forms fm hfm f hf hc
  have hno := noOcc_shared_ext hCat hNew hK hS.growInv hP.covered hext hP.runs hf (by rw [hc]; exact hnl)
  rw [hc] at hno
  have X := formRunsX_lift_shared htr hCat hNew hK hS.growInv hP.covered hext hB' hE' hml hnl
    (fun q h1 _ => hno q h1) hno' hpos (formRunsX_of_formRunsE H)
  have hTN := Record.mapTgtNodes_of_stage hS hT
  refine ⟨⟨⟨src, tgt, by rw [hlegs _ hml, hlm], by rw [hlegs _ hnl, hln]⟩, _, _, _, _, _, _, X⟩, ?_, ?_,
    codesAt_lift hCat hK hS.growInv hP.covered hext hml⟩
  · intro sa ta h it hit
    rw [hlegs _ hnl, hln] at h
    cases h
    exact itemIsNode_mono hext.programLength_le (hTN fm ⟨hfm, f, hf, hc⟩ src tgt hlm it hit)
  · rw [codesAt_lift hCat hK hS.growInv hP.covered hext hml]
    exact (codesAt_nodup_iff _).mpr H.codes

/-- **The stored form of the content of a face on the record reading every node.** -/
theorem Record.faceForm_formAtX_readAll {letters : List ℕ} {Kt : OpenKit} {r R : Record} (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hT : ExprsTgtShape r.exprs) (hP : PlusInv Cat K r) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    (hpos : ∀ q < R.program.length, 0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {fm : BVForm} (hfm : fm ∈ r.forms) {f : ℕ} (hf : f < r.faces.length) (hc : Record.faceContent r f = fm.node) :
    Record.FormAtX Cat K R.readAll fm.map fm.node ∧ Record.TgtNodesAt K R.readAll fm.node ∧
      (codesAt (Record.nodeTagged Cat K R.readAll fm.map) 0).Nodup ∧
      codesAt (Record.nodeTagged Cat K R.readAll fm.map) 0 = codesAt (Record.nodeTagged Cat K r fm.map) 0 :=
  Record.faceForm_formAtX htr hCat hNew hK hS hF hT hP (Record.extends_readAll hext) hB' hE'
    (fun q hq _ => hpos q hq) hfm hf hc (fun q hq => absurd hq (Record.readAll_notShared R q))

end Face

/-! ## The bigon and the face beyond -/

section LeafIdx

variable {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)}

theorem LeafFaces.bigonIdx_lt (h : LeafFaces r d U) : r.wlpBigonIdx d < r.faces.length :=
  faceWith_idx_lt r d ⟨_, h.bigon.1, h.bigon.2⟩

theorem LeafFaces.bigonIdx_eq (h : LeafFaces r d U) : r.faces.getD (r.wlpBigonIdx d) ([], [], 0) = r.faceWith d :=
  (faceWith_eq_getD r d ⟨_, h.bigon.1, h.bigon.2⟩).symm

theorem LeafFaces.beyondIdx_lt (h : LeafFaces r d U) : r.wlpBeyondIdx d < r.faces.length :=
  faceWith_idx_lt r _ ⟨_, h.beyond.1, h.beyond.2.1⟩

theorem LeafFaces.beyondIdx_eq (h : LeafFaces r d U) :
    r.faces.getD (r.wlpBeyondIdx d) ([], [], 0) = r.faceWith (r.graph.leafKi d) :=
  (faceWith_eq_getD r _ ⟨_, h.beyond.1, h.beyond.2.1⟩).symm

theorem LeafFaces.bigonIdx_ne (h : LeafFaces r d U) : r.wlpBigonIdx d ≠ r.wlpBeyondIdx d := by
  intro he
  have h1 := h.bigonIdx_eq
  rw [he, h.beyondIdx_eq] at h1
  exact h.beyond.2.2 (by rw [h1]; exact h.bigon.2)

end LeafIdx

/-! ## The aligned form of the bigon -/

section Aligned

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The aligned form of the bigon has the runs of its map against its node** at every record `R` extending the
record of the alignment whose nodes have their expansions, with the runs through the rotation maps, from those of the
stored form of the bigon, when no shared leaf occurs in the aligned node; the codes of the aligned map are new codes
followed by those of the map of the bigon. -/
theorem Record.leafAligned_formAtX (r : Record) (d : ℕ)
    (hb : (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length) {R : Record}
    (hR : (r.leafAligned ops d).1.Extends R) (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R)
    (hX : Record.FormAtX Cat K R (r.bigonForm d).map (r.bigonForm d).node)
    (hT : Record.TgtNodesAt K R (r.bigonForm d).node)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r.leafAligned ops d).2.node)) :
    Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.TgtNodesAt K R (r.leafAligned ops d).2.node ∧
      ∃ W, codesAt (Record.nodeTagged Cat K R (r.leafAligned ops d).2.map) 0 =
        W ++ codesAt (Record.nodeTagged Cat K R (r.bigonForm d).map) 0 ∧ W.Nodup ∧
        ∀ x ∈ W, r.exprs.length ≤ (legOfCode x).1 ∧ (legOfCode x).1 < (r.leafAligned ops d).1.exprs.length :=
  ((wlpRotStep_stage (Cat := Cat) (K := K) ops r (r.bigonForm d) hb _).runs R hR hE RA).2 hX hT hsh

end Aligned

end SymPlGH.Paper.Section14Record
