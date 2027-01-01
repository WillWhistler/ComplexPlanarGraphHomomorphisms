module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes
public import SymPlGH.Paper.Section14RecordMoveWLPInvStart
public import SymPlGH.Paper.Section14RecordMoveWLPInvGood

/-!
# The nodes of the emission occur nowhere before it (Lemma 14.11, Lemma 14.40)

Let `S` be a record whose program refers backwards and whose expressions refer below its program (`WlpGood`), with
program and expressions a prefix of those of a record `T`. A node `q` of the program of `T` written after that of `S`
occurs nowhere in `T` (`Record.absent_of_prefix_rot`) when every content of `T` is a node of `S` or the rotation of a
node of `S`, and the crossings and readout leaves of `T` are by nodes of `S`: the expansion of a node of `S` avoids
`q` (`Record.absent_of_prefix`), and so does its rotation, whose other leaves read the ports of its items, which lie
on the program of `S` (`Record.vacFree_plain`).

The record before the emission (`Record.wlpTrackPre`) is such a record for the aligned form of the bigon: its contents
are the old contents, the aligned content of the bigon and the rotated content of the face beyond, and its trees are
those of the record before the move. So the letter `pM` of the exposed wire, its dual `pD`, the letter `pA` of the
other wire and every later node occur nowhere in it (`Record.wlpTrackPre_absent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## A prefix and the rotations of its nodes -/

/-- **A node written after a prefix occurs nowhere in a record whose contents are nodes of the prefix or their
rotations** (see the head of the file). -/
theorem Record.absent_of_prefix_rot (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {S T : Record} (hg : WlpGood S) (hext : S.Extends T)
    (hB : Backward T.program) (hback : T.ExprsBackward) (hcov : Record.Covered Cat K T) {q : ℕ}
    (hq : S.program.length ≤ q) (hq' : q < T.program.length)
    (hcont : ∀ f < T.faces.length, Record.faceContent T f < S.exprs.length ∨
      ∃ c k, c < S.exprs.length ∧ T.exprs[Record.faceContent T f]? = some (.rotate c k) ∧
        c < Record.faceContent T f)
    (hcross : ∀ x ∈ Record.crossingItems T, x.2 < S.program.length)
    (hread : ∀ x ∈ Record.readoutItems T, x.2.1 < S.program.length) :
    (∀ p x, ¬ Record.WOcc Cat K T q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K T q B := by
  have hST : S.program.length ≤ T.program.length := by
    obtain ⟨more, hm⟩ := hext.program; rw [hm, List.length_append]; omega
  have hnodeS : ∀ c < S.exprs.length, T.VacNodeFree Cat K q c := by
    intro c hc x hx
    have hA := (Record.absent_of_prefix hCat hNew hK hg hext hback hcov hc hq hq').1
    rw [← nodeTagged_eq_of_plusAt hx]
    intro e he bp hbp
    by_contra hne
    obtain ⟨kd, hkd⟩ := List.exists_mem_of_ne_nil _ hne
    exact hA ⟨e.1, bp.1, kd.1, kd.2⟩ ⟨e, he, rfl, bp, hbp, rfl, hkd⟩
  have hlegsS : ∀ c < S.exprs.length, T.VacLegsFree K q c := by
    intro c hc x hx i b hi
    rw [exprLegs_extend hK hext hg.1 hg.2 (Record.exprLegs_on_wlpGood hK hg) c hc] at hx
    have hin := Record.exprLegs_on_wlpGood hK hg c x hx _ hi
    simp only [Item.InProgram] at hin
    refine ⟨by omega, fun hr => ?_⟩
    have := progReach_le hB hr (by omega)
    omega
  have hfree : ∀ f < T.faces.length,
      VacLeavesFree Cat T.program q (Record.nodeTagged Cat K T (Record.faceContent T f)) := by
    intro f hf
    rcases hcont f hf with h | ⟨c, k, hc, he, hlt⟩
    · exact (hnodeS _ h).tagged hq'
    · obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
      have hp : VacPlain (VacGood T.program q) (fun a => T.VacNodeFree Cat K q a ∧ T.VacLegsFree K q a)
          (Record.faceContent T f) T.exprs[Record.faceContent T f] := by
        rw [hej]; exact ⟨hlt, hnodeS c hc, hlegsS c hc⟩
      exact (Record.vacFree_plain hB hFR hq' hj hp).1.tagged hq'
  refine Record.absent_of_ports hfree (fun x hx => ?_) (fun x hx => ?_)
  · have h1 := hcross x hx
    exact (hFC T.program hB x.2 (by omega) q hq').2.2 (by omega)
  · have h1 := hread x hx
    exact (hFC T.program hB x.2.1 (by omega) q hq').2.2 (by omega)

/-! ## The record before the emission -/

section Pre

variable {Kt' : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem LeafFaces.bigonIdx_lt_occ {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (h : LeafFaces r d U) :
    r.wlpBigonIdx d < r.faces.length :=
  faceWith_idx_lt r d ⟨_, h.bigon.1, h.bigon.2⟩

theorem LeafFaces.beyondIdx_lt_occ {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (h : LeafFaces r d U) :
    r.wlpBeyondIdx d < r.faces.length :=
  faceWith_idx_lt r _ ⟨_, h.beyond.1, h.beyond.2.1⟩

theorem LeafFaces.beyondIdx_eq_occ {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (h : LeafFaces r d U) :
    r.faces.getD (r.wlpBeyondIdx d) ([], [], 0) = r.faceWith (r.graph.leafKi d) :=
  (faceWith_eq_getD r _ ⟨_, h.beyond.1, h.beyond.2.1⟩).symm

theorem LeafFaces.bigonIdx_ne_beyondIdx_occ {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)}
    (h : LeafFaces r d U) : r.wlpBigonIdx d ≠ r.wlpBeyondIdx d := by
  intro he
  have h1 : r.faces.getD (r.wlpBigonIdx d) ([], [], 0) = r.faceWith d :=
    (faceWith_eq_getD r d ⟨_, h.bigon.1, h.bigon.2⟩).symm
  rw [he, h.beyondIdx_eq_occ] at h1
  exact h.beyond.2.2 (by rw [h1]; exact h.bigon.2)

theorem Record.rotWrap_getD_other_occ (s : Record) {fi f : ℕ} (R : List RItem) (c'' : ℕ) (h : f ≠ fi) :
    (s.rotWrap fi R c'').faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
  show (s.faces.set fi _).getD f _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm h)]

theorem Record.rotWrap_getD_same_occ (s : Record) {fi : ℕ} (R : List RItem) (c'' : ℕ) (h : fi < s.faces.length) :
    (s.rotWrap fi R c'').faces.getD fi ([], [], 0) = ((s.faces.getD fi ([], [], 0)).1, [R], c'') := by
  show (s.faces.set fi _).getD fi _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem Record.wlpFormBeyond_node_occ (r : Record) (d : ℕ) :
    (r.wlpFormBeyond d).node = (r.faceWith (r.graph.leafKi d)).2.2 := by
  unfold Record.wlpFormBeyond
  cases h : r.forms.find? (fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)) with
  | none => rfl
  | some fm => simpa using List.find?_some h

/-- The faces of the record before the emission other than the bigon and the rotated face beyond are those of `r`. -/
theorem Record.wlpTrackPre_getD_old (r F : Record) (d : ℕ) {f : ℕ} (hb : f ≠ r.wlpBigonIdx d)
    (hy : f ≠ r.wlpBeyondIdx d ∨ r.wlpPre d = []) :
    (r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  have hA : (r.wlpTrackAlign ops d F).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
    unfold Record.wlpTrackAlign
    split
    · rfl
    · exact Record.rotWrap_getD_other_occ _ _ _ hb
  unfold Record.wlpTrackPre
  split
  · exact hA
  · rename_i hne
    rcases hy with hy | hy
    · rw [Record.rotWrap_getD_other_occ _ _ _ hy]; exact hA
    · exact absurd hy hne

/-- **The aligned record is a good prefix of the record before the emission**: its program refers backwards and its
expressions below it, its program and expressions are a prefix of those of the record before the emission, and it
holds the expressions of `r` and the aligned content. -/
theorem Record.leafAligned_prefix_pre (hK : K.DetachedLocal) {Kt : OpenKit} {letters₀ : List ℕ} {r F : Record}
    {d : ℕ} (hS : StageInv K letters₀ r) (hFS : r.FormsSound K Kt) (hF : LeafFaces r d (r.leafU d)) {side : Bool}
    (hEF : WlpExt (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F) :
    WlpGood (r.leafAligned ops d).1 ∧ (r.leafAligned ops d).1.Extends (r.wlpTrackPre ops cT dT d F) ∧
      r.exprs.length ≤ (r.leafAligned ops d).1.exprs.length ∧
      (r.leafAligned ops d).2.node < (r.leafAligned ops d).1.exprs.length ∧
      r.program.length ≤ (r.leafAligned ops d).1.program.length := by
  obtain ⟨hp, he, -, -, -⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  have hP : LeafForms r d := leafForms_of hFS.2 hF
  have hn : (r.bigonForm d).node < r.exprs.length := (fb_lt hS hP).1
  have hg : WlpGood r := ⟨hS.backward, hS.exprsBelow⟩
  have hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length := by
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    show it.node < _
    refine faceWith_items_lt hS hF.bigon.1 it ((faceReading_mem_iff _ _).mp ?_)
    unfold Record.bigonPre at hit
    split at hit
    · simp at hit
    · exact List.mem_of_mem_take hit
  obtain ⟨gA, lA, -, nA, -⟩ := wlpRotStep_val ops hK hg (r.bigonForm d) hn ((r.bigonPre d).map r.wlpItemPair) hl₁
  have hrS : WlpExt r (r.leafAligned ops d).1 := wlpRotStep_ext ops r (r.bigonForm d) _
  have hSE : WlpExt (r.leafAligned ops d).1 (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 := by
    unfold emitStep
    split
    · exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
    · exact ⟨⟨_, Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hSE.trans hEF
  refine ⟨gA, ⟨⟨mp, by rw [hp, hmp]⟩, ⟨me, by rw [he, hme]⟩⟩, lA, nA, ?_⟩
  obtain ⟨m, hm⟩ := hrS.1; rw [hm, List.length_append]; omega

/-- **A node written after the aligned record occurs in no expansion of one of its nodes**, on the record before the
emission. -/
theorem Record.wlpTrackPre_absent_node (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d : ℕ}
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d)) {side : Bool}
    (hEF : WlpExt (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hcov : Record.Covered Cat K F) {c : ℕ} (hc : c < (r.leafAligned ops d).1.exprs.length)
    {q : ℕ} (hq : (r.leafAligned ops d).1.program.length ≤ q) (hq' : q < F.program.length) :
    ∀ X, ¬ OccAt (Cat.plusProgram (r.wlpTrackPre ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) c)
      (Cat.flatAddr (r.wlpTrackPre ops cT dT d F).program q) X := by
  obtain ⟨hp, he, -, -, -⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨gS, hext, -, -, -⟩ := Record.leafAligned_prefix_pre ops cT dT hK hS hFS hF hEF
  have hback : (r.wlpTrackPre ops cT dT d F).ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hcovT : Record.Covered Cat K (r.wlpTrackPre ops cT dT d F) := by
    unfold Record.Covered at hcov ⊢; rw [hp, he]; exact hcov
  exact (Record.absent_of_prefix hCat hNew hK gS hext hback hcovT hc hq (by rw [hp]; exact hq')).1

/-- **The nodes of the emission and every later node occur nowhere in the record before the emission** (see the
head of the file). -/
theorem Record.wlpTrackPre_absent (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {Kt : OpenKit} {letters₀ letters' : List ℕ} {r F : Record} {d : ℕ}
    (hS : StageInv K letters₀ r) (hS' : StageInv K letters' F) (hFS : r.FormsSound K Kt)
    (hF : LeafFaces r d (r.leafU d)) {side : Bool}
    (hEF : WlpExt (emitStep ops cT side (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d)
      ((r.wlpPre d).map r.wlpItemPair)).1 F)
    (hcov : Record.Covered Cat K F)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    {q : ℕ} (hq : (r.leafAligned ops d).1.program.length ≤ q) (hq' : q < F.program.length) :
    (∀ p x, ¬ Record.WOcc Cat K (r.wlpTrackPre ops cT dT d F) q p x) ∧
      ∀ B, ¬ Record.WBlockAt Cat K (r.wlpTrackPre ops cT dT d F) q B := by
  obtain ⟨hp, he, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  set T := r.wlpTrackPre ops cT dT d F with hT
  set S := (r.leafAligned ops d).1 with hSdef
  obtain ⟨gS, hext, lS, nS, hrSp⟩ := Record.leafAligned_prefix_pre ops cT dT hK hS hFS hF hEF
  have hB : Backward T.program := by rw [hp]; exact hS'.backward
  have hback : T.ExprsBackward := by
    have h := hS'.exprBackward
    unfold Record.ExprsBackward at h ⊢
    simp only [he]; exact h
  have hcovT : Record.Covered Cat K T := by
    unfold Record.Covered at hcov ⊢; rw [hp, he]; exact hcov
  -- the contents of the old faces
  have hold : ∀ f < r.faces.length, Record.faceContent r f < r.exprs.length := by
    intro f hf
    rcases stageInv_faceContent_lt hS f with h | h
    · exact h
    · rw [h] at hf; simp at hf
  have hne := hF.bigonIdx_ne_beyondIdx_occ
  refine Record.absent_of_prefix_rot hCat hNew hK hFC hFR gS hext hB hback hcovT hq (by rw [hp]; exact hq')
    (fun f hf => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [hlen] at hf
    by_cases hb : f = r.wlpBigonIdx d
    · subst hb; left; rw [hPc]; exact nS
    by_cases hy : f = r.wlpBeyondIdx d ∧ r.wlpPre d ≠ []
    · obtain ⟨rfl, hpre⟩ := hy
      right
      obtain ⟨x, l, hxl⟩ : ∃ x l, (r.wlpPre d).map r.wlpItemPair = x :: l := by
        cases h : (r.wlpPre d).map r.wlpItemPair with
        | nil => exact absurd (List.map_eq_nil_iff.mp h) hpre
        | cons x l => exact ⟨x, l, rfl⟩
      obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) x l
      set n₀ := (r.wlpTrackS₀ ops cT dT d).exprs.length with hn₀
      have hle₀ : r.exprs.length ≤ n₀ := by
        rw [hn₀]; show r.exprs.length ≤ (r.exprs ++ _).length; simp
      have hc : Record.faceContent T (r.wlpBeyondIdx d) = n₀ + 4 := by
        have hA : (r.wlpTrackAlign ops d F).faces.length = r.faces.length := by
          unfold Record.wlpTrackAlign; split
          · rfl
          · exact List.length_set ..
        unfold Record.faceContent
        rw [hT]; unfold Record.wlpTrackPre; rw [if_neg hpre, Record.rotWrap_getD_same_occ _ _ _ (by rw [hA]; exact hf)]
        show (r.wlpPreNode ops cT dT d) = _
        unfold Record.wlpPreNode; rw [hxl]; exact hnode
      have hcb : (r.wlpFormBeyond d).node < r.exprs.length := by
        rw [Record.wlpFormBeyond_node_occ]
        have := hold _ hF.beyondIdx_lt_occ
        unfold Record.faceContent at this; rwa [hF.beyondIdx_eq_occ] at this
      obtain ⟨⟨mp', hmp'⟩, ⟨me', hme'⟩⟩ := hx
      have hlt4 : n₀ + 4 < (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) (x :: l)).1.exprs.length :=
        (List.getElem?_eq_some_iff.mp hget).1
      refine ⟨(r.wlpFormBeyond d).node, (itemsString (r.wlpTrackS₀ ops cT dT d).program (x :: l)).length,
        by omega, ?_, by rw [hc]; omega⟩
      rw [hc, he, hme', ← hxl, List.getElem?_append_left (by rw [hxl]; exact hlt4), hxl, hget]
    · have hy' : f ≠ r.wlpBeyondIdx d ∨ r.wlpPre d = [] := by
        by_cases h1 : f = r.wlpBeyondIdx d
        · right; by_contra h2; exact hy ⟨h1, h2⟩
        · left; exact h1
      left
      have e : Record.faceContent T f = Record.faceContent r f := by
        unfold Record.faceContent; rw [hT, Record.wlpTrackPre_getD_old ops cT dT r F d hb hy']
      rw [e]; have := hold f hf; omega
  · have hx' : x ∈ Record.crossingItems r := by
      unfold Record.crossingItems at hx ⊢; rwa [Record.wlpTrackPre_trees ops cT dT r F d] at hx
    unfold Record.crossingItems at hx'
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hx'
    have := RTree.crossKN_below t (hS.treesBelow t ht) x hmem
    omega
  · have hx' : x ∈ Record.readoutItems r := by
      unfold Record.readoutItems at hx ⊢; rwa [Record.wlpTrackPre_trees ops cT dT r F d] at hx
    unfold Record.readoutItems at hx'
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hx'
    have := RTree.readKND_below t (hS.treesBelow t ht) x hmem
    omega

end Pre

end SymPlGH.Paper.Section14Record
