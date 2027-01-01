module

public import SymPlGH.Paper.Section14CompositeDiscsStagesRot
public import SymPlGH.Paper.Section14CompositeSourcesMoveShaded
public import SymPlGH.Paper.Section14RecordMoveShadedSpot
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedAgree
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount

/-!
# The discs at the shaded bigon (Lemma 14.9(a) on records; Section 14.10, Lemma 14.43)

The merged content of the shaded bigon (`sbPipe`) is written by rotations of the two contents, cups placed in them,
a juxtaposition with the gathering map and closings. The juxtaposition (`sbJuxt`) writes the one critical node of the
move: the composite of the gathering map, a local tensor with a part in its port, with the tensor product of the two
maps of the stored forms, which have discs and legs; the new form takes the scalar times that composite as its map, and
the new content is the juxtaposition of the two contents. The rotations grow the record when the sides of the
rotations are read and their items are nodes of the program. So the shaded bigon checks the discs
(`sbF_moveSpecDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-! ## The juxtaposition -/

/-- **The juxtaposition of two contents with the gathering map grows the record.** -/
theorem dGrow_sbJuxt (s : Record) (fB fD : ℕ) : Record.DGrow Cat dimE K wk m leg bank s (s.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  rotate_left
  · exact Record.DGrow.refl s
  next f₁ f₂ hf₁ hf₂ =>
  dsimp only
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := Record.sbOptWires R L
  set tgt := Record.sbOptWires f₁.right f₁.left ++ Record.sbOptWires f₂.right f₂.left
  set n₀ := s.program.length
  set g := s.exprs.length
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set new : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g ci with hnew
  set r₁ : Record := { s with program := s.program ++ Record.sbWireNodes K (src ++ tgt) }
  set s' : Record := { r₁.pushExprs new with
      faces := (r₁.pushExprs new).faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := ((r₁.pushExprs new).forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h } with hs'
  have hn : s'.exprs = s.exprs ++ new := by simp [hs', r₁, Record.pushExprs_exprs]
  have hp : s'.program = s.program ++ Record.sbWireNodes K (src ++ tgt) := by
    simp [hs', r₁, Record.pushExprs_program]
  have hl : s'.exprs.length = g + 5 := by rw [hn]; simp [new, juxtNodes, g]
  obtain ⟨hm₁, hn₁⟩ := Record.formOfNode_mem_node hf₁
  obtain ⟨hm₂, hn₂⟩ := Record.formOfNode_mem_node hf₂
  refine ⟨⟨⟨_, hp⟩, ⟨_, hn⟩⟩, ?_, fun hb Rf hR hH hF => ?_⟩
  · intro hb h hh
    simp only [hs', Record.pushExprs_forms, List.mem_map, List.mem_filter] at hh
    obtain ⟨h', ⟨hh', -⟩, rfl⟩ := hh
    split_ifs
    · exact ⟨ops.gather_bankR _ _ _ _ (hb f₁ hm₁).1 (hb f₁ hm₁).2 (hb f₂ hm₂).1 (hb f₂ hm₂).2,
        ops.gather_bankL _ _ _ _ (hb f₁ hm₁).1 (hb f₁ hm₁).2 (hb f₂ hm₂).1 (hb f₂ hm₂).2⟩
    · exact hb h' hh'
  have a0 := at_new hn hR (i := 0) (by simp [new, juxtNodes])
  have a1 := at_new hn hR (i := 1) (by simp [new, juxtNodes])
  have a2 := at_new hn hR (i := 2) (by simp [new, juxtNodes])
  have a3 := at_new hn hR (i := 3) (by simp [new, juxtNodes])
  have a4 := at_new hn hR (i := 4) (by simp [new, juxtNodes])
  simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.add_zero] at a0 a1 a2 a3 a4
  have hmap₁ := hF.maps f₁ hm₁
  have hmap₂ := hF.maps f₂ hm₂
  refine ⟨⟨fun h hh => ?_, fun f hf => ?_, hF.zero⟩, fun j hj1 hj2 hlt e he hce => ?_⟩
  · simp only [hs', Record.pushExprs_forms, List.mem_map, List.mem_filter] at hh
    obtain ⟨h', ⟨hh', -⟩, rfl⟩ := hh
    split_ifs
    · exact ⟨by rw [hl]; show g + 3 < g + 5; omega, not_loose_scalar a3 (not_loose_of_kind a2 trivial)⟩
    · exact hF.old (by rw [hl]; omega) hh'
  · have hf' : f ∈ ((r₁.pushExprs new).faces.modify fB fun f => (f.1, f.2.1, g + 4)) := hf
    rcases mem_modify_or _ _ fB f hf' with h | ⟨y, -, rfl⟩
    · rw [Record.pushExprs_faces] at h; exact hF.faces f h
    · refine not_loose_juxt a4 ?_ ?_
      · rw [hn₁]; exact hF.content fB
      · rw [hn₂]; exact hF.content fD
  · obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 hj2 he
    simp only [new, juxtNodes, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi
    match i, hi, hie with
    | 0, _, hie => simp only [new, juxtNodes, List.cons_append, List.getElem_cons_zero] at hie
                   subst hie; exact absurd hce (by simp [ENode.DiscCritical])
    | 1, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                     List.getElem_cons_zero] at hie
                   subst hie; exact absurd hce (by simp [ENode.DiscCritical])
    | 2, _, _ =>
        have hB₁ := bodied_of_nodeDisc (hlt f₁.map (by omega)) hmap₁.2
        have hB₂ := bodied_of_nodeDisc (hlt f₂.map (by omega)) hmap₂.2
        exact nodeDisc_mcomp a2 (by omega) (by omega) (portPos_fixedMap hH.covered a0).1
          (bodied_mtensor a1 (by omega) (by omega) hB₁ hB₂)
    | 3, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                     List.getElem_cons_zero] at hie
                   subst hie; exact absurd hce (by simp [ENode.DiscCritical])
    | 4, _, hie => simp only [new, juxtNodes, List.cons_append, List.nil_append, List.getElem_cons_succ,
                     List.getElem_cons_zero] at hie
                   subst hie; exact absurd hce (by simp [ENode.DiscCritical])

/-! ## Closings and cups -/

/-- **A closing of the content of a face with its stored form grows the record.** -/
theorem dGrow_closeFace (r₀ : Record) (fi pos p₀ : ℕ) : Record.DGrow Cat dimE K wk m leg bank r₀
    (match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀) := by
  split
  · next fm hfo =>
    set s' := ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).setForm fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩ with hs'
    have hn : s'.exprs = r₀.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by
      simp [hs', Record.setForm, Record.setContent, Record.pushExprs_exprs]
    have hl : r₀.exprs.length + 2 = s'.exprs.length := by rw [hn]; simp
    obtain ⟨hfm, hnode⟩ := Record.formOfNode_mem_node hfo
    refine ⟨⟨⟨[], by simp [hs', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, ?_,
      fun _ Rf hR _ hF => ⟨⟨?_, ?_, hF.zero⟩, dCrit_of_none hn hR (fun e he => ?_)⟩⟩
    · intro hb g hg
      simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · exact hb fm hfm
      · exact hb h hh
    · intro g hg
      simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · have a0 := at_new hn hR (i := 0) (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at a0
        exact ⟨by rw [← hl]; show r₀.exprs.length < r₀.exprs.length + 2; omega,
          not_loose_close a0 (hF.maps fm hfm).2⟩
      · exact hF.old (by rw [← hl]; omega) hh
    · intro f hf
      have hf' : f ∈ ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
          (r₀.exprs.length + 1)).faces := hf
      rcases faces_setContent hf' with h | h
      · rw [Record.pushExprs_faces] at h; exact hF.faces f h
      · have a1 := at_new hn hR (i := 1) (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a1
        rw [h]
        refine not_loose_close a1 ?_
        rw [hnode]; exact hF.content fi
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.DiscCritical]
  · exact Record.DGrow.refl r₀

/-- **The closing of the content of a face grows the record.** -/
theorem dGrow_sbClose (s : Record) (fi pos p : ℕ) (dual : Bool) :
    Record.DGrow Cat dimE K wk m leg bank s (s.sbClose fi pos p dual) := by
  have g₀ : Record.DGrow Cat dimE K wk m leg bank s
      (if dual then { s with program := s.program ++ [.dual p] } else s) := by
    by_cases hd : dual
    · simp only [hd, ↓reduceIte]; exact dGrow_pushWord s _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact Record.DGrow.refl s
  exact g₀.trans (dGrow_closeFace _ fi pos _)

theorem dGrow_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record),
      Record.DGrow Cat dimE K wk m leg bank s (Record.sbCloses ws fi l its s)
  | [], _, s => Record.DGrow.refl s
  | (_, p, _) :: rest, _, s => (dGrow_sbClose s fi _ p _).trans (dGrow_sbCloses ws fi rest _ _)

theorem dGrow_sbCupsP (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), Record.DGrow Cat dimE K wk m leg bank s (Record.sbCupsP fi ws l pos s)
  | [], _, s => Record.DGrow.refl s
  | _ :: l, pos, s => (dGrow_cupFace s _ fi pos).trans (dGrow_sbCupsP fi ws l _ _)

theorem sbCupsP_program_eq (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), (Record.sbCupsP fi ws l pos s).program = s.program
  | [], _, _ => rfl
  | _ :: l, pos, s => by
      rw [Record.sbCupsP, sbCupsP_program_eq fi ws l]
      unfold Record.cupFace; split
      · rfl
      · simp [Record.setForm, Record.setContent, Record.pushExprs_program]

/-! ## The pipeline -/

/-- The words of a program that extends to a program on the listed letters are on the listed letters. -/
theorem onWord_of_ext {ws W : WordProgram} (hW : ∀ p < W.length, MagicBlocks.OnWord letters (W.word p))
    (h : ∃ more, W = ws ++ more) : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p) := by
  obtain ⟨more, rfl⟩ := h
  intro p hp
  have := hW p (by simp; omega)
  rwa [WordProgram.word_append _ _ hp] at this

/-- A program that extends a program that extends `ws` extends `ws`. -/
theorem progExt_trans {a b c : WordProgram} (h₁ : ∃ more, b = a ++ more) (h₂ : ∃ more, c = b ++ more) :
    ∃ more, c = a ++ more := by
  obtain ⟨m₁, rfl⟩ := h₁; obtain ⟨m₂, rfl⟩ := h₂; exact ⟨m₁ ++ m₂, by simp⟩

theorem rotItems_program_ext (fi : ℕ) :
    ∀ (its : List Section14Record.Item) (s : Record), ∃ more, (Record.rotItems ops fi its s).program = s.program ++ more
  | [], s => ⟨[], by simp [Record.rotItems]⟩
  | it :: its, s => by
      obtain ⟨m₁, h₁⟩ := rotItemFace_program_ext (ops := ops) s fi it
      obtain ⟨m₂, h₂⟩ := rotItems_program_ext fi its (s.rotItemFace ops fi it)
      exact ⟨m₁ ++ m₂, by
        show (Record.rotItems ops fi its (s.rotItemFace ops fi it)).program = _
        rw [h₂, h₁, List.append_assoc]⟩

theorem sbWrapF_program_ext (fi : ℕ) (l : List ℕ) (o : Option ℕ) (s : Record) :
    ∃ more, (Record.sbWrapF ops fi l o s).program = s.program ++ more := by
  cases o with
  | none => exact ⟨[], by simp [Record.sbWrapF]⟩
  | some p =>
    obtain ⟨m₁, h₁⟩ := rotItems_program_ext ops fi [.node p false] (Record.sbCupsP fi s.program l 0 s)
    exact ⟨m₁, by show (Record.rotItems ops fi _ _).program = _; rw [h₁, sbCupsP_program_eq]⟩

theorem sbJuxt_program_ext (s : Record) (fB fD : ℕ) : ∃ more, (s.sbJuxt ops fB fD).program = s.program ++ more := by
  unfold Record.sbJuxt
  split
  · exact ⟨_, by simp [Record.pushExprs_program]; rfl⟩
  · exact ⟨[], by simp⟩

theorem sbClose_program_ext (s : Record) (fi pos p : ℕ) (dual : Bool) :
    ∃ more, (s.sbClose fi pos p dual).program = s.program ++ more := by
  unfold Record.sbClose
  cases dual
  · dsimp only
    split
    · exact ⟨[], by simp [Record.setForm, Record.setContent, Record.pushExprs_program]⟩
    · exact ⟨[], by simp⟩
  · dsimp only
    split
    · exact ⟨_, by simp [Record.setForm, Record.setContent, Record.pushExprs_program]; rfl⟩
    · exact ⟨_, rfl⟩

theorem sbCloses_program_ext (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record),
      ∃ more, (Record.sbCloses ws fi l its s).program = s.program ++ more
  | [], _, s => ⟨[], by simp [Record.sbCloses]⟩
  | (key, p, inv) :: rest, its, s => by
      obtain ⟨m₁, h₁⟩ := sbClose_program_ext s fi
        (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (!inv)
      obtain ⟨m₂, h₂⟩ := sbCloses_program_ext ws fi rest (its.filter fun it => decide (it.key ≠ key))
        (s.sbClose fi (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (!inv))
      exact ⟨m₁ ++ m₂, by
        show (Record.sbCloses ws fi rest _ _).program = _
        rw [h₂, h₁, List.append_assoc]⟩

variable (hR : RotReadSpec Cat dimE wk m leg ops)
include hR

theorem dGrow_sbWrapF (fi : ℕ) (l : List ℕ) (o : Option ℕ) (s : Record)
    (hp : ∀ p, o = some p → p < s.program.length)
    (hon : ∀ p < (Record.sbWrapF ops fi l o s).program.length,
      MagicBlocks.OnWord letters ((Record.sbWrapF ops fi l o s).program.word p)) :
    Record.DGrow Cat dimE K wk m leg bank s (Record.sbWrapF ops fi l o s) := by
  cases o with
  | none => exact Record.DGrow.refl s
  | some p =>
    refine (dGrow_sbCupsP fi s.program l 0 s).trans (dGrow_rotItems hR fi _ _ ?_ ?_ hon)
    · intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      show p < (Record.sbCupsP fi s.program l 0 s).program.length
      rw [sbCupsP_program_eq]; exact hp p rfl
    · intro it hit a ha
      simp only [List.mem_singleton] at hit
      subst hit; cases ha

/-- **The pipeline of the shaded bigon grows the record**, when its items are nodes of the program and its final
program is on the listed letters. -/
theorem dGrow_sbPipe (r : Record) (d : ℕ)
    (hin : ∀ it ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++ r.sbIts₆ d,
      it.InProgram (r.sb d).program ∧ ∀ a, it ≠ .wire a)
    (hpL : ∀ p, (r.sbParts d).sLL.1 = some p → p < (r.sb d).program.length)
    (hpI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sb d).program.length)
    (hon : ∀ p < (r.sbPipe d ops).program.length,
      MagicBlocks.OnWord letters ((r.sbPipe d ops).program.word p)) :
    Record.DGrow Cat dimE K wk m leg bank (r.sbScratch d) (r.sbPipe d ops) := by
  unfold Record.sbPipe at hon ⊢
  dsimp only at hon ⊢
  set r₀ := r.sbScratch d
  set its₁ := (r.sbRot₁ d).map r.itemOf
  set its₂ := (r.sbRot₂ d).map r.itemOf
  set r₁ := Record.rotItems ops 0 its₁ r₀
  set r₂ := Record.rotItems ops 1 its₂ r₁
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  set its₆ := (match (r.sbParts d).sI.1 with | some p => [Section14Record.Item.node p true] | none => []) ++
    (r.sbRest₂ d).map r.itemOf with hits₆
  set r₆ := Record.rotItems ops 0 its₆ r₅
  set r₇ := Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d) r₆
  have hP0 : r₀.program = (r.sb d).program := rfl
  have e1 := rotItems_program_ext ops 0 its₁ r₀
  have e2 := rotItems_program_ext ops 1 its₂ r₁
  have e3 := sbWrapF_program_ext ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂
  have e4 := sbWrapF_program_ext ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  have e5 : ∃ more, r₅.program = r₄.program ++ more := sbJuxt_program_ext ops r₄ 1 0
  have e6 := rotItems_program_ext ops 0 its₆ r₅
  have e7 := sbCloses_program_ext (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d) r₆
  have flip : ∀ {a b : WordProgram}, (∃ more, a = b ++ more) → ∃ more, a = b ++ more := id
  have o6 := onWord_of_ext hon (flip e7)
  have o4 := onWord_of_ext o6 (progExt_trans e5 e6)
  have o3 := onWord_of_ext o4 e4
  have o2 := onWord_of_ext o3 e3
  have o1 := onWord_of_ext o2 e2
  have x1 : ∃ more, r₁.program = (r.sb d).program ++ more := by rw [← hP0]; exact e1
  have x2 : ∃ more, r₂.program = (r.sb d).program ++ more := progExt_trans x1 e2
  have x3 : ∃ more, r₃.program = (r.sb d).program ++ more := progExt_trans x2 e3
  have x5 : ∃ more, r₅.program = (r.sb d).program ++ more := progExt_trans (progExt_trans x3 e4) e5
  have inProgram : ∀ {ws : WordProgram}, (∃ more, ws = (r.sb d).program ++ more) → ∀ it : Section14Record.Item, it.InProgram (r.sb d).program →
      it.InProgram ws := by
    intro ws h it hit; obtain ⟨more, rfl⟩ := h; exact hit.append _
  have nw : ∀ (l : List Section14Record.Item), (∀ it ∈ l, ∀ a, it ≠ .wire a) →
      ∀ it ∈ l, ∀ a, it = .wire a → a.1 ∈ letters := fun l h it hit a e => absurd e (h it hit a)
  have g1 : Record.DGrow Cat dimE K wk m leg bank r₀ r₁ :=
    dGrow_rotItems hR 0 its₁ r₀ (fun it h => (hin it (List.mem_append_left _ (List.mem_append_left _ h))).1)
      (nw _ fun it h => (hin it (List.mem_append_left _ (List.mem_append_left _ h))).2) o1
  have g2 : Record.DGrow Cat dimE K wk m leg bank r₁ r₂ :=
    dGrow_rotItems hR 1 its₂ r₁ (fun it h => inProgram x1 it (hin it (List.mem_append_left _ (List.mem_append_right _ h))).1)
      (nw _ fun it h => (hin it (List.mem_append_left _ (List.mem_append_right _ h))).2) o2
  have g3 : Record.DGrow Cat dimE K wk m leg bank r₂ r₃ :=
    dGrow_sbWrapF ops hR 0 _ _ r₂ (fun p hp => by
      obtain ⟨more, hm⟩ := x2; rw [hm]; have := hpL p hp; simp; omega) o3
  have g4 : Record.DGrow Cat dimE K wk m leg bank r₃ r₄ :=
    dGrow_sbWrapF ops hR 1 _ _ r₃ (fun p hp => by
      obtain ⟨more, hm⟩ := x3; rw [hm]; have := hpI p hp; simp; omega) o4
  have g5 : Record.DGrow Cat dimE K wk m leg bank r₄ r₅ :=
    (dGrow_sbJuxt ops r₄ 1 0).trans (dGrow_dropFace _ 0)
  have h6 : ∀ it ∈ its₆, it ∈ r.sbIts₆ d := fun it h => h
  have g6 : Record.DGrow Cat dimE K wk m leg bank r₅ r₆ :=
    dGrow_rotItems hR 0 its₆ r₅ (fun it h => inProgram x5 it (hin it (List.mem_append_right _ (h6 it h))).1)
      (nw _ fun it h => (hin it (List.mem_append_right _ (h6 it h))).2) o6
  have g7 : Record.DGrow Cat dimE K wk m leg bank r₆ r₇ := dGrow_sbCloses _ 0 _ _ _
  exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))

omit hR in
theorem getD_mem_or_default {α : Type} (l : List α) (i : ℕ) (dflt : α) : l.getD i dflt ∈ l ∨ l.getD i dflt = dflt := by
  by_cases h : i < l.length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (by omega))

omit hR in
/-- **The record on which the merged content is written grows from the record.** -/
theorem dGrow_sbScratch {r : Record} (hI : RunInv K r) (d : ℕ) :
    Record.DGrow Cat dimE K wk m leg bank r (r.sbScratch d) := by
  obtain ⟨⟨more, hm⟩, -⟩ := Record.sb_extends hI d
  have hface : ∀ f ∈ (r.sbScratch d).faces, f ∈ r.faces ∨ f.2.2 = 0 := by
    intro f hf
    simp only [Record.sbScratch, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · rcases getD_mem_or_default r.faces (faceOf r (r.graph.sbQ d)) ([], [], 0) with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold Record.sbF₁; rw [h])
    · rcases getD_mem_or_default r.faces (faceOf r (r.graph.sbP d)) ([], [], 0) with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold Record.sbF₂; rw [h])
    · unfold Record.sbRestFaces at hf
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
      rcases getD_mem_or_default r.faces i ([], [], 0) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h])
  refine ⟨⟨⟨more, by simp [Record.sbScratch, hm]⟩, ⟨[], by simp [Record.sbScratch]⟩⟩, fun hb => hb,
    fun _ Rf _ _ hF => ⟨⟨fun fm hfm => hF.maps fm hfm, fun f hf => ?_, hF.zero⟩, ?_⟩⟩
  · rcases hface f hf with h | h
    · exact hF.faces f h
    · rw [h]; exact hF.zero
  · intro j h1 h2; simp [Record.sbScratch] at h2; omega

section Move

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp) {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded bigon checks the discs** (Lemma 14.9(a) on records), when the sides of the rotations are read. -/
theorem sbF_moveSpecDisc :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank .shadedBigon (fun r d => some (r.sbF d ops)) := by
  refine moveSpecDisc_of_dGrow D fun x r r' d hH hA hop hH' => ?_
  simp only [Option.some.injEq] at hop
  subst hop
  have hI := hH.1
  obtain ⟨nm, Dt, _, _, e, st, ds, c, e₀, hSb, -⟩ := sbAt_of_holds D hH hA
  obtain ⟨h₁, h₂⟩ := hSb.faces_mem
  obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', -, -, -, hon', -, -⟩ := hH'
  refine ⟨r.sbPipe d ops, (dGrow_sbScratch hI d).trans (dGrow_sbPipe ops hR r d
    (Record.sb_pipeItems hI d h₁ h₂) (Record.sb_pL_lt hI d) (Record.sb_pI_lt hI d) hon'), rfl, rfl, rfl⟩

end Move

end SymPlGH.Paper.Section14Composite
