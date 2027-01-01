module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexKeys
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvClear
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordMoveWLPInvStart

/-!
# The runs of the stored forms through the clearing of a vertex (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The clearing of a vertex (`Record.clearVertex`) places cups face after face (`clearVertex_eq_cupAll`); a cup placed in
a content is placed at the same letter in the map of its form, and the form of the content becomes the new form. So
every stored form of the cleared record is reached from a stored form of the record before it by a path of cups placed
in pairs, at nodes written by the clearing (`CupPairPath`), and the content of every face from the old content by a
path of placed cups (`CupNodePath`, `CvFormsTrack`). A node written by the clearing has one node below it on such a
path, so the old form whose path ends at the content of a face is the form of the old content of that face
(`CupNodePath.start_unique`).

On the expansions of the cleared record the runs of the map of an old form against its node are those of the record
before (`formRunsX_lift_lt`: the shared leaves among the old nodes stay, `clearVertex_shared`); a cup placed in both
keeps them (`formAtX_placeCup`), no shared leaf occurring in the content of a face of the cleared record; the markers
of the map stay along the path, with their codes (`codes_lift`), and the maps and the contents lie below disjoint
lists of nodes (`codesOther_of_belowSep`). So the clearing keeps the runs of the stored forms
(`formsRun_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Paths of placed cups -/

/-- **A node reached from `a` by cups placed at nodes from `N` on**, in the list of nodes `E`. -/
inductive CupNodePath (N : ℕ) (E : List ENode) (a : ℕ) : ℕ → Prop
  | refl : CupNodePath N E a a
  | step {b c p n : ℕ} : CupNodePath N E a b → N ≤ c → E[c]? = some (.placeCup p b n) → CupNodePath N E a c

/-- **A map and a node reached from `a` by cups placed in pairs at nodes from `N` on**: each step places the cup of
the same node at the same letter in both, at later nodes. -/
inductive CupPairPath (N : ℕ) (E : List ENode) (a : ℕ × ℕ) : ℕ × ℕ → Prop
  | refl : CupPairPath N E a a
  | step {b : ℕ × ℕ} {m c p n : ℕ} : CupPairPath N E a b → N ≤ m → N ≤ c → b.1 < m → b.2 < c →
      E[m]? = some (.placeCup p b.1 n) → E[c]? = some (.placeCup p b.2 n) → CupPairPath N E a (m, c)

theorem cv_lt_of_getElem? {E : List ENode} {i : ℕ} {e : ENode} (h : E[i]? = some e) : i < E.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem cv_getElem?_append {E : List ENode} {i : ℕ} {e : ENode} (h : E[i]? = some e) (es : List ENode) :
    (E ++ es)[i]? = some e := by
  rw [List.getElem?_append_left (cv_lt_of_getElem? h)]; exact h

theorem CupNodePath.append {N : ℕ} {E : List ENode} {a b : ℕ} (h : CupNodePath N E a b) (es : List ENode) :
    CupNodePath N (E ++ es) a b := by
  induction h with
  | refl => exact .refl
  | step _ hN he ih => exact .step ih hN (cv_getElem?_append he es)

theorem CupPairPath.append {N : ℕ} {E : List ENode} {a b : ℕ × ℕ} (h : CupPairPath N E a b) (es : List ENode) :
    CupPairPath N (E ++ es) a b := by
  induction h with
  | refl => exact .refl
  | step _ hNm hNc hm hc em ec ih =>
    exact .step ih hNm hNc hm hc (cv_getElem?_append em es) (cv_getElem?_append ec es)

/-- The nodes of a path of pairs form a path of placed cups. -/
theorem CupPairPath.node {N : ℕ} {E : List ENode} {a b : ℕ × ℕ} (h : CupPairPath N E a b) :
    CupNodePath N E a.2 b.2 := by
  induction h with
  | refl => exact .refl
  | step _ _ hNc _ _ _ ec ih => exact .step ih hNc ec

/-- **A path of placed cups from below `N` has one start**: a node from `N` on is a placed cup on one node. -/
theorem CupNodePath.start_unique {N : ℕ} {E : List ENode} {a b : ℕ} (h : CupNodePath N E a b) :
    ∀ {a' : ℕ}, CupNodePath N E a' b → a < N → a' < N → a = a' := by
  induction h with
  | refl =>
    intro a' h' ha ha'
    cases h' with
    | refl => rfl
    | step _ hN _ => omega
  | @step b c p n h₀ hN he ih =>
    intro a' h' ha ha'
    cases h' with
    | refl => omega
    | @step b' _ p' n' h₀' _ he' =>
      rw [he] at he'
      simp only [Option.some.injEq, ENode.placeCup.injEq] at he'
      obtain ⟨-, rfl, -⟩ := he'
      exact ih h₀' ha ha'

/-! ## The forms and the contents along the cups of the clearing -/

/-- **The forms and the contents of a record between the base of the clearing and the cleared record**, against the
record `r` before the clearing: the expressions extend those of `r`, every form lies below the expressions and is
reached from a form of `r` by cups placed in pairs at new nodes, and the content of every face is reached from the
old content by placed cups at new nodes. -/
structure CvFormsTrack (r R : Record) : Prop where
  exprs : ∃ es, R.exprs = r.exprs ++ es
  forms : ∀ g ∈ R.forms, g.map < R.exprs.length ∧ g.node < R.exprs.length ∧
    ∃ fm ∈ r.forms, CupPairPath r.exprs.length R.exprs (fm.map, fm.node) (g.map, g.node)
  faces : R.faces.length = r.faces.length
  contents : ∀ i < r.faces.length, CupNodePath r.exprs.length R.exprs (r.cvFaceContent i) (R.cvFaceContent i)

theorem cv_content_modify (R : Record) (fi i : ℕ) (hi : i < R.faces.length) (n : ℕ) :
    (R.faces.modify fi fun f => (f.1, f.2.1, n)).getD i ([], [], 0) =
      if fi = i then ((R.faces[i]).1, (R.faces[i]).2.1, n) else R.faces[i] := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact hi), List.getElem_modify]

/-- **One cup placed keeps the track.** -/
theorem CvFormsTrack.cupStep {r R : Record} (h : CvFormsTrack r R) (fi : ℕ) (c : ℕ × ℕ) :
    CvFormsTrack r (R.cupStep fi c) := by
  obtain ⟨es, hes⟩ := h.exprs
  have hN : r.exprs.length ≤ R.exprs.length := by rw [hes, List.length_append]; omega
  cases hfd : R.forms.find? (fun g => g.node == R.cvFaceContent fi) with
  | none =>
    have e : R.cupStep fi c = { R with
        exprs := R.exprs ++ [.placeCup c.2 (R.cvFaceContent fi) c.1]
        faces := R.faces.modify fi fun f => (f.1, f.2.1, R.exprs.length) } := by
      simp only [Record.cupStep, placeOneCup, hfd]
    rw [e]
    refine ⟨⟨es ++ [_], by rw [hes, List.append_assoc]⟩, fun g hg => ?_, by simp [h.faces], fun i hi => ?_⟩
    · obtain ⟨h₁, h₂, fm, hfm, hp⟩ := h.forms g hg
      exact ⟨by simp; omega, by simp; omega, fm, hfm, hp.append _⟩
    · have hiR : i < R.faces.length := by rw [h.faces]; exact hi
      have hc := (h.contents i hi).append [.placeCup c.2 (R.cvFaceContent fi) c.1]
      show CupNodePath _ _ _ (((R.faces.modify fi fun f => (f.1, f.2.1, R.exprs.length)).getD i ([], [], 0)).2.2)
      rw [cv_content_modify R fi i hiR]
      split
      · next he =>
        subst he
        show CupNodePath _ _ _ R.exprs.length
        refine .step (p := c.2) (n := c.1) hc hN ?_
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      · have e2 : R.cvFaceContent i = (R.faces[i]).2.2 := by
          unfold Record.cvFaceContent; rw [List.getD_eq_getElem _ _ hiR]
        rw [← e2]; exact hc
  | some fm =>
    have hfm : fm ∈ R.forms := List.mem_of_find?_eq_some hfd
    have hnode : fm.node = R.cvFaceContent fi := by
      have := List.find?_some hfd; simpa using this
    rw [cupStep_eq hfd]
    have ex : ((R.pushExpr (.placeCup c.2 fm.map c.1)).pushExpr (.placeCup c.2 (R.cvFaceContent fi) c.1)).exprs =
        R.exprs ++ [.placeCup c.2 fm.map c.1, .placeCup c.2 (R.cvFaceContent fi) c.1] := by
      simp [Record.pushExpr]
    obtain ⟨hm₀, hn₀, fm₀, hfm₀, hp₀⟩ := h.forms fm hfm
    have g0 : (R.exprs ++ [ENode.placeCup c.2 fm.map c.1, .placeCup c.2 (R.cvFaceContent fi) c.1])[R.exprs.length]? =
        some (.placeCup c.2 fm.map c.1) := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have g1 : (R.exprs ++ [ENode.placeCup c.2 fm.map c.1, .placeCup c.2 (R.cvFaceContent fi) c.1])[R.exprs.length + 1]? =
        some (.placeCup c.2 (R.cvFaceContent fi) c.1) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
    refine ⟨⟨es ++ [_, _], by rw [ex, hes, List.append_assoc]⟩, fun g hg => ?_, by simp [h.faces], fun i hi => ?_⟩
    · show g.map < ((R.pushExpr _).pushExpr _).exprs.length ∧ g.node < ((R.pushExpr _).pushExpr _).exprs.length ∧
        ∃ fm ∈ r.forms, CupPairPath r.exprs.length ((R.pushExpr _).pushExpr _).exprs (fm.map, fm.node) (g.map, g.node)
      rw [ex]
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      split
      · refine ⟨by simp [cupForm], by simp [cupForm], fm₀, hfm₀, ?_⟩
        show CupPairPath _ _ _ (R.exprs.length, R.exprs.length + 1)
        refine .step (hp₀.append _) hN (by omega) hm₀ (by omega) g0 ?_
        rw [hnode]; exact g1
      · obtain ⟨h₁, h₂, fm', hfm', hp⟩ := h.forms g₀ hg₀
        exact ⟨by simp; omega, by simp; omega, fm', hfm', hp.append _⟩
    · have hiR : i < R.faces.length := by rw [h.faces]; exact hi
      have hc := (h.contents i hi).append [.placeCup c.2 fm.map c.1, .placeCup c.2 (R.cvFaceContent fi) c.1]
      show CupNodePath _ ((R.pushExpr _).pushExpr _).exprs _
        (((R.faces.modify fi fun f => (f.1, f.2.1, R.exprs.length + 1)).getD i ([], [], 0)).2.2)
      rw [ex, cv_content_modify R fi i hiR]
      split
      · next he =>
        subst he
        show CupNodePath _ _ _ (R.exprs.length + 1)
        exact .step hc (by omega) g1
      · have e2 : R.cvFaceContent i = (R.faces[i]).2.2 := by
          unfold Record.cvFaceContent; rw [List.getD_eq_getElem _ _ hiR]
        rw [← e2]; exact hc

theorem CvFormsTrack.cupSteps {r : Record} (fi : ℕ) : ∀ (cups : List (ℕ × ℕ)) {R : Record}, CvFormsTrack r R →
    CvFormsTrack r (R.cupSteps fi cups)
  | [], _, h => h
  | c :: cs, R, h => CvFormsTrack.cupSteps fi cs (R := R.cupStep fi c) (h.cupStep fi c)

theorem CvFormsTrack.cupAll {r : Record} (cupsOf : ℕ → List (ℕ × ℕ)) : ∀ (n : ℕ) {R : Record} (k : ℕ),
    CvFormsTrack r R → CvFormsTrack r (R.cupAll cupsOf k n)
  | 0, _, _, h => h
  | n + 1, R, k, h => CvFormsTrack.cupAll cupsOf n (R := R.cupSteps k (cupsOf k)) (k + 1)
      (CvFormsTrack.cupSteps k (cupsOf k) h)

/-- **The cleared record is tracked**: its forms come from the old forms, its contents from the old contents, by
the cups of the clearing. -/
theorem clearVertex_track {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree}
    {gp : List (Option ℕ)} {ws : WordProgram} (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    CvFormsTrack r (r.clearVertex x) := by
  rw [clearVertex_eq_cupAll hd]
  refine CvFormsTrack.cupAll _ _ 0 ⟨⟨[], by simp [Record.clearBase]⟩, fun g hg => ?_, by simp [Record.clearBase],
    fun i _ => ?_⟩
  · obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems g hg
    exact ⟨(lt_of_exprLegs_some hlm : g.map < r.exprs.length), (lt_of_exprLegs_some hln : g.node < r.exprs.length),
      g, hg, .refl⟩
  · have e : (r.clearBase x ch gp ws).cvFaceContent i = r.cvFaceContent i := by
      unfold Record.cvFaceContent Record.clearBase
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases r.faces[i]? <;> rfl
    rw [e]; exact .refl

/-! ## The runs along the cups -/

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The runs of a map against a node pass along a path of cups placed in pairs**, on the expansions of one record,
when no shared leaf occurs in the last node. -/
theorem formAtX_cupPairPath {R : Record} (hE : Record.ExpOK Cat K R) {N : ℕ} {a b : ℕ × ℕ}
    (h : CupPairPath N R.exprs a b) :
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R b.2) → Record.FormAtX Cat K R a.1 a.2 →
      Record.FormAtX Cat K R b.1 b.2 := by
  induction h with
  | refl => exact fun _ H => H
  | @step b m c p n _ _ _ hm hc em ec ih =>
    intro hsh H
    have hclen := cv_lt_of_getElem? ec
    obtain ⟨s, t, hl, -⟩ := hE.typed b.2 (by omega)
    obtain ⟨c₁, c₂, hs, -⟩ := exprLegs_placeCup_of hE.typed ec hc hl
    have hsh₀ : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R b.2) := by
      have h' := hsh
      change Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c) at h'
      rw [nodeTagged_placeCup hE ec hc hl hs] at h'
      exact h'.comp_left
    exact formAtX_placeCup hE em ec hm hc (ih hsh₀ H) hsh

/-- **The markers of the map stay along a path of placed cups.** -/
theorem markers_cupPairPath {R : Record} (hE : Record.ExpOK Cat K R) {N : ℕ} {a b : ℕ × ℕ}
    (h : CupPairPath N R.exprs a b) :
    markers (Record.nodeTagged Cat K R b.1) = markers (Record.nodeTagged Cat K R a.1) := by
  induction h with
  | refl => rfl
  | @step b m c p n _ _ _ hm _ em _ ih =>
    have hmlen := cv_lt_of_getElem? em
    obtain ⟨s, t, hl, -⟩ := hE.typed b.1 (by omega)
    obtain ⟨c₁, c₂, hs, -⟩ := exprLegs_placeCup_of hE.typed em hm hl
    show markers (Record.nodeTagged Cat K R m) = _
    rw [nodeTagged_placeCup hE em hm hl hs, markers_comp0 _ _ (cupStepM_leaves_noTable Cat R.program _ _ _)]
    exact ih

/-! ## The clearing keeps the runs of the stored forms -/

theorem cv_sharedLeaf_lt {R : Record} {q : ℕ} (h : Record.SharedLeaf K R q) : q < R.program.length := by
  obtain ⟨⟨c, o, hlet, -⟩, -⟩ := h
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at hlet
  cases hlet

/-- **The clearing of a vertex keeps the runs of the stored forms** (proof of Theorem 14.10, `Clearing`; proof of
Lemma 14.23, `Boxes`). -/
theorem formsRun_clearVertex (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hS' : StageInv K letters (r.clearVertex x))
    (hl : Cat.WordsListed (r.clearVertex x).program) (hold : Cat.OldWords (r.clearVertex x).program)
    (hP : PlusInv Cat K r) (hR' : PlusRunInvW Cat K (r.clearVertex x)) :
    Record.FormsRun Cat K (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact hP.forms
  | some v =>
    obtain ⟨ρ, ch, gp, ws⟩ := v
    have T : CvFormsTrack r (r.clearVertex x) := clearVertex_track hS hd
    obtain ⟨es, hes⟩ := T.exprs
    obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
    have hprog : (r.clearVertex x).program = ws := Record.clearVertex_program hd
    have hext : r.Extends (r.clearVertex x) := ⟨⟨more, by rw [hprog, hws]⟩, ⟨es, hes⟩⟩
    have hcovR : (r.clearVertex x).Covered Cat K := clearVertex_covered Cat K hCat hK hS hP.covered x
    have hE : Record.ExpOK Cat K (r.clearVertex x) := ⟨hl, hold, hS'.typed, hcovR⟩
    have hGI := hS.growInv
    have E₁ : Record.ExtOK Cat K r (r.clearGrown x) :=
      ⟨hCat, hNew, hK, hGI, hP.covered, Record.clearGrown_progGrow hS x⟩
    have hsh : ∀ q < r.program.length, Record.SharedLeaf K (r.clearVertex x) q ↔ Record.SharedLeaf K r q :=
      fun q hq => (clearVertex_shared hs hS hd hS' q hq).trans (E₁.shared hq)
    have hE' : ∀ e ∈ r.exprs, e.NodesBelow (r.clearVertex x).program.length := fun e he =>
      cvNodesBelow_mono hext.programLength_le e (hS.exprsBelow e he)
    intro fm' hfm' f hf hcf
    obtain ⟨-, -, fm, hfm, hpath⟩ := T.forms fm' hfm'
    have hfr : f < r.faces.length := by rw [← T.faces]; exact hf
    obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems fm hfm
    have hnlt := lt_of_exprLegs_some hln
    have hmlt := lt_of_exprLegs_some hlm
    have hcr : Record.faceContent r f < r.exprs.length := by
      have e : Record.faceContent r f = (r.faces[f]).2.2 := by
        unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hfr]
      rw [e]; exact face_content_lt hS.contentItems (List.getElem_mem hfr)
    have hface : Record.faceContent r f = fm.node := by
      have hc : CupNodePath r.exprs.length (r.clearVertex x).exprs (Record.faceContent r f) fm'.node := by
        rw [← hcf]; exact T.contents f hfr
      exact hc.start_unique hpath.node hcr hnlt
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hP.forms fm hfm f hfr hface
    have X := formRunsX_lift_lt htr hCat hNew hK hGI hP.covered hext hS'.backward hE' hsh hmlt hnlt
      (formRunsX_of_formRunsE H)
    have hA : Record.FormAtX Cat K (r.clearVertex x) fm.map fm.node := by
      refine ⟨⟨src, tgt, ?_, ?_⟩, _, _, _, _, _, _, X⟩
      · rw [exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hmlt]; exact hlm
      · rw [exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hnlt]; exact hln
    have hno : Record.NoShOcc Cat K (r.clearVertex x) (Record.nodeTagged Cat K (r.clearVertex x) fm'.node) := by
      intro q hq p y hy
      refine hR'.sharedNoOcc q (cv_sharedLeaf_lt hq) hq p (.content f y) ?_
      show f < (r.clearVertex x).faces.length ∧ _
      exact ⟨hf, by rw [hcf]; exact hy⟩
    obtain ⟨-, back', fwd', bBack', bFwd', NewM', NewC', X'⟩ := formAtX_cupPairPath hE hpath hno hA
    refine ⟨back', fwd', bBack', bFwd', NewM', NewC',
      formRunsE_of_formRunsX X' rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) ?_ ?_⟩
    · rw [markers_cupPairPath hE hpath]
      exact codes_lift hCat hK hGI hP.covered hext hmlt H.codes
    · exact codesOther_of_belowSep htr hcovR hS'.belowSep hfm'

end SymPlGH.Paper.Section14Record
