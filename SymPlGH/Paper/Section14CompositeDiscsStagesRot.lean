module

public import SymPlGH.Paper.Section14CompositeDiscsStages
public import SymPlGH.Paper.Section14CompositeDiscsRotation
public import SymPlGH.Paper.Section14RecordMoveM2Bounds
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The rotation of a content along the steps of a move (Section 14.10, Lemma 14.43, 'The map of a form')

The rotation of the content of a face across the string of a node of the program appends the two sides, the map of
the rotation, a fixed scalar and the rotated node (`rotateNodes`); its stored form takes the scalar times the map of
the rotation as its map, which is not loose, and carries its bank wires across the string. The map of the rotation
is the one critical node: it has its disc, since the map of the old form is an earlier node that is not loose, when its
sides are read (`RotReadSpec`, a property of the catalogue at the rotations of banked forms). So the rotation grows the
record (`dGrow_rotFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) {K : RecordKit} (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The sides of the rotations of banked forms are read**: the map of the rotation of a banked form across the
string of a node of the program on the listed letters reads its two sides in every final record. -/
def RotReadSpec : Prop :=
  ∀ (s : Record) (fm : BVForm) (p k : ℕ), p < s.program.length → k = (s.program.word p).length → fm.Banked bank →
    MagicBlocks.OnWord letters (s.program.word p) → ∀ Rf, (s.pushExprs (rotateNodes ops s fm p k)).Extends Rf →
      Record.DiscHyps Cat dimE K wk m leg Rf →
        Record.RotRead Cat leg K Rf (s.exprs.length + 2) s.exprs.length (s.exprs.length + 1) fm.map k

variable {Cat dimE wk m leg ops}

theorem rotSideNode_not_discCritical (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    ¬ ENode.DiscCritical (rotSideNode ops s Q p o) := by
  cases o <;> simp [rotSideNode, ENode.DiscCritical]

/-- The rotated form is banked when the old form is. -/
theorem rotateForm_banked' (r : Record) (f : BVForm) (p : ℕ) (hon : MagicBlocks.OnWord letters (r.program.word p))
    (h : f.Banked bank) : (rotateForm ops r f p).Banked bank := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact ops.rotWire_bank _ _ _ (h.1 b hb) hon
  · simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact ops.rotWire_bank _ _ _ (h.2 b hb) hon

/-- **The rotation of the content of a face grows the record**, when the sides of the rotations are read. -/
theorem dGrow_rotFace (hR : RotReadSpec Cat dimE wk m leg ops) (s : Record) (fi p k : ℕ) (hp : p < s.program.length)
    (hk : k = (s.program.word p).length) (hon : MagicBlocks.OnWord letters (s.program.word p)) :
    Record.DGrow Cat dimE K wk m leg bank s (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Record.DGrow.refl s
  next fm hfo =>
  obtain ⟨hfm, -⟩ := Record.formOfNode_mem_node hfo
  set s' := (((s.pushExprs (rotateNodes ops s fm p k)).setContent fi (s.exprs.length + 4)).setForm fm.node
      (rotateForm ops s fm p)) with hs'
  have hn : s'.exprs = s.exprs ++ rotateNodes ops s fm p k := by
    simp [hs', Record.setForm, Record.setContent, Record.pushExprs_exprs]
  have hl : s'.exprs.length = s.exprs.length + 5 := by rw [hn]; simp [rotateNodes]
  have hext : (s.pushExprs (rotateNodes ops s fm p k)).Extends s' :=
    ⟨⟨[], by simp [hs', Record.setForm, Record.setContent]⟩, ⟨[], by simp [hs', Record.setForm, Record.setContent]⟩⟩
  refine ⟨⟨⟨[], by simp [hs', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, ?_,
    fun hb Rf hRf hH hF => ⟨⟨?_, ?_, hF.zero⟩, ?_⟩⟩
  · intro hb g hg
    simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · exact rotateForm_banked' s fm p hon (hb fm hfm)
    · exact hb h hh
  · intro g hg
    simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
      have a3 := at_new hn hRf (i := 3) (by simp [rotateNodes])
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
      refine ⟨by rw [hl]; show s.exprs.length + 3 < s.exprs.length + 5; omega, ?_⟩
      exact not_loose_scalar a3 (not_loose_of_kind a2 trivial)
    · exact hF.old (by rw [hl]; omega) hh
  · intro f hf
    have hf' : f ∈ ((s.pushExprs (rotateNodes ops s fm p k)).setContent fi (s.exprs.length + 4)).faces := hf
    rcases faces_setContent hf' with h | h
    · rw [Record.pushExprs_faces] at h; exact hF.faces f h
    · have a4 := at_new hn hRf (i := 4) (by simp [rotateNodes])
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a4
      rw [h]; exact not_loose_of_kind a4 trivial
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hRf hj1 hj2 he
    simp only [rotateNodes, List.length_cons, List.length_nil] at hi
    have a2 := at_new hn hRf (i := 2) (by simp [rotateNodes])
    simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at a2
    match i, hi, hie with
    | 0, _, hie =>
        simp only [rotateNodes, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hmap := (hF.maps fm hfm)
        have hJ := (hlt fm.map (by omega)).1 hmap.2
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (hR s fm p k hp hk (hb fm hfm) hon Rf (extends_trans hext hRf) hH)
    | 3, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])
    | 4, _, hie =>
        simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

/-! ## Rotations by items -/

theorem rotItemFace_program_ext (s : Record) (fi : ℕ) (it : Section14Record.Item) :
    ∃ more, (s.rotItemFace ops fi it).program = s.program ++ more := by
  unfold Record.rotItemFace
  split
  · exact ⟨[], by rw [rotFace_program]; simp⟩
  · exact ⟨_, by rw [rotFace_program]; rfl⟩
  · exact ⟨_, by rw [rotFace_program]; rfl⟩

/-- **The rotation of the content of a face by an item grows the record**, when the item is a node of the program or
a letter of the listed letters and the words of the program are on the listed letters. -/
theorem dGrow_rotItemFace (hR : RotReadSpec Cat dimE wk m leg ops) (s : Record) (fi : ℕ) (it : Section14Record.Item)
    (hin : it.InProgram s.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters)
    (hon : ∀ p < (s.rotItemFace ops fi it).program.length,
      MagicBlocks.OnWord letters ((s.rotItemFace ops fi it).program.word p)) :
    Record.DGrow Cat dimE K wk m leg bank s (s.rotItemFace ops fi it) := by
  unfold Record.rotItemFace at hon ⊢
  split at hon
  · next p =>
    rw [rotFace_program] at hon
    exact dGrow_rotFace hR s fi p _ hin rfl (hon p hin)
  · next p =>
    rw [rotFace_program] at hon
    have hl : s.program.length < (s.pushWord (.dual p)).program.length := by simp [Record.pushWord]
    refine (dGrow_pushWord s _).trans (dGrow_rotFace hR _ fi _ _ hl ?_ (hon _ hl))
    show (s.program.word p).length = ((s.program ++ [WordNode.dual p]).word s.program.length).length
    rw [Section14Record.word_snoc]
    simp [WordNode.read, WordNode.dualWord]
  · next a =>
    rw [rotFace_program] at hon
    have hl : s.program.length < (s.pushWord (.letter a.1 (!a.2))).program.length := by simp [Record.pushWord]
    refine (dGrow_pushWord s _).trans (dGrow_rotFace hR _ fi _ _ hl ?_ (hon _ hl))
    show 1 = ((s.program ++ [WordNode.letter a.1 (!a.2)]).word s.program.length).length
    rw [Section14Record.word_snoc]
    rfl

/-- **The rotations of the content of a face by items grow the record**, when the items are nodes of the program or
letters of the listed letters and the words of the final program are on the listed letters. -/
theorem dGrow_rotItems (hR : RotReadSpec Cat dimE wk m leg ops) (fi : ℕ) :
    ∀ (its : List Section14Record.Item) (s : Record), (∀ it ∈ its, it.InProgram s.program) →
      (∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters) →
      (∀ p < (Record.rotItems ops fi its s).program.length,
        MagicBlocks.OnWord letters ((Record.rotItems ops fi its s).program.word p)) →
      Record.DGrow Cat dimE K wk m leg bank s (Record.rotItems ops fi its s)
  | [], s, _, _, _ => Record.DGrow.refl s
  | it :: its, s, hin, hwire, hon => by
    obtain ⟨more, hmore⟩ := rotItemFace_program_ext (ops := ops) s fi it
    have hin' : ∀ x ∈ its, x.InProgram (s.rotItemFace ops fi it).program := by
      intro x hx; rw [hmore]; exact (hin x (List.mem_cons_of_mem _ hx)).append _
    have ih := dGrow_rotItems hR fi its (s.rotItemFace ops fi it) hin'
      (fun x hx => hwire x (List.mem_cons_of_mem _ hx)) hon
    obtain ⟨more', hmore'⟩ := ih.ext.program
    refine (dGrow_rotItemFace hR s fi it (hin it List.mem_cons_self) (hwire it List.mem_cons_self)
      fun p hp => ?_).trans ih
    have e : Record.rotItems ops fi (it :: its) s = Record.rotItems ops fi its (s.rotItemFace ops fi it) := rfl
    have := hon p (by rw [e, hmore']; simp; omega)
    rw [e, hmore', WordProgram.word_append _ _ hp] at this
    exact this

end SymPlGH.Paper.Section14Composite
