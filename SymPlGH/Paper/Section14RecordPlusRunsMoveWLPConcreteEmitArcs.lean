module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitExpr
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# The created runs of a content replaced through the map of its stored form (Lemma 14.40)

Let the new content `E` of the face `fi` hold the map `J` of a stored form after `oJ` leaves (`ExprEmbed`), its
displacement letters and the letters outside `J`, with the letters of a new readout leaf `κ₀`, being the created
letters (`Record.SwapContent`). The letters outside `J` (`emitOut`) are attached to the places of the source of `J`
or lie on runs of their own (`Record.EmitOuter`): each place `k` of the source of `J` has an outer end `oEnd k` on the
run of its letter, carrying the `k`-th source letter, with its auxiliary flag and its start (a leg where the letter
leaves forwards); a run of its own has two ends and one start.

When the marker of `J` on the run of a source letter has the auxiliary flag of that letter and starts exactly when the
letter is read as a dual, and no run of `J` joins two places of its source (`Record.EmitSrcEnds`), every created run
has exactly two ends (`Record.SwapContent.emit_newArcs`) and, with an auxiliary end, exactly one start
(`Record.SwapContent.emit_newStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The letter at the place `k` of the source of an expression. -/
def srcAt (W : WordProgram) (J : CExpr P.R.signature) (k : ℕ) : ℕ × ℕ := RunEndPt.letter W J (.src k)

/-- **The outer letters**: the letters of the face `fi` outside `J`, and the letters of the readout leaf `κ₀`. -/
def emitOut (fi κ₀ oJ nJ : ℕ) : WPos → Prop
  | .content f y => f = fi ∧ ¬ EmbIn oJ nJ y
  | .side κ _ _ => κ = κ₀

variable (Cat K) in
/-- **The outer part of the new content** (see the head of the file). -/
structure Record.EmitOuter (s' : Record) (fi κ₀ oJ : ℕ) (W : WordProgram) (J : CExpr P.R.signature)
    (srcL : ℕ → Letter) (oEnd : ℕ → WPos) (olab : WPos → ℕ ⊕ ℕ) (iEnd₁ iEnd₂ : ℕ → WPos) : Prop where
  end_ : ∀ k < (runSrc W J 0).length, Record.WEnd Cat K s' (oEnd k)
  out : ∀ k < (runSrc W J 0).length, emitOut fi κ₀ oJ (leafCount J) (oEnd k)
  label : ∀ k < (runSrc W J 0).length, olab (oEnd k) = .inl k
  link : ∀ k < (runSrc W J 0).length, Record.WLinked Cat K s' (.content fi (shiftL oJ (srcAt W J k))) (oEnd k)
  join : ∀ a b, Record.WJoin Cat K s' a b → emitOut fi κ₀ oJ (leafCount J) a →
    emitOut fi κ₀ oJ (leafCount J) b → olab a = olab b
  joinJ : ∀ a y, emitOut fi κ₀ oJ (leafCount J) a → EmbIn oJ (leafCount J) y →
    (Record.WJoin Cat K s' a (.content fi y) ∨ Record.WJoin Cat K s' (.content fi y) a) →
    ∃ k < (runSrc W J 0).length, unshiftL oJ y = srcAt W J k ∧ olab a = .inl k
  attached : ∀ x k, (Record.WLetter Cat K s' x ∨ Record.WEnd Cat K s' x) → emitOut fi κ₀ oJ (leafCount J) x →
    olab x = .inl k →
    k < (runSrc W J 0).length ∧ Record.WLinked Cat K s' x (.content fi (shiftL oJ (srcAt W J k)))
  attachEnd : ∀ c k, Record.WEnd Cat K s' c → emitOut fi κ₀ oJ (leafCount J) c → olab c = .inl k → c = oEnd k
  inner : ∀ x j, Record.WLetter Cat K s' x → emitOut fi κ₀ oJ (leafCount J) x → olab x = .inr j →
    iEnd₁ j ≠ iEnd₂ j ∧ Record.WEnd Cat K s' (iEnd₁ j) ∧ Record.WEnd Cat K s' (iEnd₂ j) ∧
      Record.WLinked Cat K s' x (iEnd₁ j) ∧ Record.WLinked Cat K s' x (iEnd₂ j)
  innerEnds : ∀ c j, Record.WEnd Cat K s' c → emitOut fi κ₀ oJ (leafCount J) c → olab c = .inr j →
    c = iEnd₁ j ∨ c = iEnd₂ j
  innerStart : ∀ x j, Record.WLetter Cat K s' x → emitOut fi κ₀ oJ (leafCount J) x → olab x = .inr j →
    (Record.AuxAt Cat K s' (iEnd₁ j) ∨ Record.AuxAt Cat K s' (iEnd₂ j)) →
    (Record.StartAt Cat K s' (iEnd₁ j) ∧ ¬ Record.StartAt Cat K s' (iEnd₂ j)) ∨
      (¬ Record.StartAt Cat K s' (iEnd₁ j) ∧ Record.StartAt Cat K s' (iEnd₂ j))
  aux : ∀ k < (runSrc W J 0).length, Record.AuxAt Cat K s' (oEnd k) ↔ Cat.isColour (srcL k) = false
  start : ∀ k < (runSrc W J 0).length,
    Record.StartAt Cat K s' (oEnd k) ↔ ((srcL k).2 = false ∧ Cat.isColour (srcL k) = false)

variable (Cat K) in
/-- **The ends of the runs of the source of `J`**: the marker on the run of the `k`-th source letter carries its
auxiliary flag and starts exactly when it is read as a dual; no run joins two places of the source. -/
structure Record.EmitSrcEnds (s : Record) (W : WordProgram) (J : CExpr P.R.signature) (srcL : ℕ → Letter) : Prop where
  ends : ∀ k < (runSrc W J 0).length, ∀ e ∈ markers J, ExprLinked W J (srcAt W J k) (e.1, 0) →
    Record.markerAux Cat K s e = !Cat.isColour (srcL k) ∧
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        ((srcL k).2 && !Cat.isColour (srcL k))
  sep : ∀ k < (runSrc W J 0).length, ∀ k' < (runSrc W J 0).length,
    ExprLinked W J (srcAt W J k) (srcAt W J k') → k = k'

/-- The end points of the run of `J` through a letter. -/
def jEnds (W : WordProgram) (J : CExpr P.R.signature) (y : ℕ × ℕ) (q : RunEndPt) : Prop :=
  q.Valid W J ∧ ExprLinked W J y (q.letter W J)

/-- **The class of a created letter**: the end points of its run in `J`, or the run of its own. -/
def emitCls (fi oJ : ℕ) (W : WordProgram) (J : CExpr P.R.signature) (olab : WPos → ℕ ⊕ ℕ) (x : WPos) :
    (RunEndPt → Prop) ⊕ ℕ :=
  match x with
  | .content f y =>
    if f = fi ∧ EmbIn oJ (leafCount J) y then .inl (jEnds W J (unshiftL oJ y))
    else match olab x with
      | .inl k => .inl (jEnds W J (srcAt W J k))
      | .inr j => .inr j
  | .side _ _ _ =>
    match olab x with
    | .inl k => .inl (jEnds W J (srcAt W J k))
    | .inr j => .inr j

theorem jEnds_congr {W : WordProgram} {J : CExpr P.R.signature} {y y' : ℕ × ℕ} (h : ExprLinked W J y y') :
    jEnds W J y = jEnds W J y' := by
  funext q
  exact propext ⟨fun ⟨hv, hl⟩ => ⟨hv, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hl⟩,
    fun ⟨hv, hl⟩ => ⟨hv, Relation.EqvGen.trans _ _ _ h hl⟩⟩

theorem emitCls_out {fi κ₀ oJ : ℕ} {W : WordProgram} {J : CExpr P.R.signature} {olab : WPos → ℕ ⊕ ℕ} {x : WPos}
    (hx : emitOut fi κ₀ oJ (leafCount J) x) :
    emitCls fi oJ W J olab x = match olab x with
      | .inl k => .inl (jEnds W J (srcAt W J k))
      | .inr j => .inr j := by
  cases x with
  | content f y =>
    obtain ⟨rfl, hy⟩ := hx
    simp only [emitCls, hy, and_false, if_false]
  | side κ c k => rfl

theorem emitCls_in {fi oJ : ℕ} {W : WordProgram} {J : CExpr P.R.signature} {olab : WPos → ℕ ⊕ ℕ} {y : ℕ × ℕ}
    (hy : EmbIn oJ (leafCount J) y) :
    emitCls fi oJ W J olab (.content fi y) = .inl (jEnds W J (unshiftL oJ y)) := by
  simp only [emitCls, hy, and_self, if_true]


section Arcs

variable {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool} {E J C : CExpr P.R.signature} {oJ : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
  {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos} {olab : WPos → ℕ ⊕ ℕ}
  {iEnd₁ iEnd₂ : ℕ → WPos}
  (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C (embNew oJ (leafCount J) NewM) NewC
    (fun x => back (unshiftL oJ x)) (fun y => shiftL oJ (fwd y)) TE
    ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
  (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
  (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
  (O : Record.EmitOuter Cat K s' fi κ₀ oJ (Cat.plusProgram s.program) J srcL oEnd olab iEnd₁ iEnd₂)
  (hTE : ∀ vb ∈ TE, ¬ EmbIn oJ (leafCount J) vb.1)

theorem emit_new_cases {x : WPos} (h : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) x) :
    emitOut fi κ₀ oJ (leafCount J) x ∨
      ∃ y, x = .content fi y ∧ EmbIn oJ (leafCount J) y ∧ NewM (unshiftL oJ y) := by
  cases x with
  | content f y =>
    obtain ⟨rfl, h | h⟩ := h
    · exact .inl ⟨rfl, h⟩
    · by_cases hy : EmbIn oJ (leafCount J) y
      · exact .inr ⟨y, rfl, hy, h⟩
      · exact .inl ⟨rfl, hy⟩
  | side κ c k => exact .inl h

theorem emit_out_new {x : WPos} (h : emitOut fi κ₀ oJ (leafCount J) x) :
    swapNew fi κ₀ (embNew oJ (leafCount J) NewM) x := by
  cases x with
  | content f y => exact ⟨h.1, .inl h.2⟩
  | side κ c k => exact h

theorem emitOut_content {fi κ₀ oJ nJ : ℕ} {y : ℕ × ℕ} (hy : ¬ EmbIn oJ nJ y) :
    emitOut fi κ₀ oJ nJ (.content fi y) := ⟨rfl, hy⟩

theorem emitOut_side {fi κ₀ oJ nJ κ c k : ℕ} (h : κ = κ₀) : emitOut fi κ₀ oJ nJ (.side κ c k) := h

include H M O hTE in
theorem Record.SwapContent.emit_cls_join (a b : WPos) (h : Record.WJoin Cat K s' a b)
    (ha : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) a) :
    emitCls fi oJ (Cat.plusProgram s.program) J olab a = emitCls fi oJ (Cat.plusProgram s.program) J olab b := by
  have hb := (H.new_join a b h).mp ha
  cases a with
  | content f y =>
    cases b with
    | content f' z =>
      have hj := h
      obtain ⟨rfl, -, φ, hj⟩ := hj
      have hf : f = fi := ha.1
      rw [hf] at h hj ⊢
      rw [H.plusProgram, H.content_fi] at hj
      rcases M.joins y z φ hj with ⟨hy, hz, hjj⟩ | ⟨hy, hz⟩ | ⟨hy, hz, -⟩ | ⟨hy, hz, -⟩
      · rw [emitCls_in hy, emitCls_in hz, jEnds_congr (Relation.EqvGen.rel _ _ ⟨φ, hjj⟩)]
      · rw [emitCls_out (emitOut_content (κ₀ := κ₀) hy), emitCls_out (emitOut_content (κ₀ := κ₀) hz),
          O.join _ _ h (emitOut_content hy) (emitOut_content hz)]
      · obtain ⟨k, -, hk, hl⟩ := O.joinJ _ z (emitOut_content hy) hz (.inl h)
        rw [emitCls_out (emitOut_content (κ₀ := κ₀) hy), emitCls_in hz, hl, hk]
      · obtain ⟨k, -, hk, hl⟩ := O.joinJ _ y (emitOut_content hz) hy (.inr h)
        rw [emitCls_out (emitOut_content (κ₀ := κ₀) hz), emitCls_in hy, hl, hk]
    | side κ c k =>
      have hκ : κ = κ₀ := hb
      have hf : f = fi := ha.1
      rw [hf] at h ha ⊢
      have hy : ¬ EmbIn oJ (leafCount J) y := by
        intro hy
        obtain ⟨-, j, b', hx, -⟩ := h
        rw [H.plusProgram, H.content_fi, H.tgt] at hx
        have hm : (y, b') ∈ (if side then TE ++ (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)
            else (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ) ++ TE) := List.mem_of_getElem? hx
        have hnew : embNew oJ (leafCount J) NewM y := ha.2
        cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_append] at hm <;>
          rcases hm with hm | hm
        · exact H.tgtOld _ hm hnew
        · exact hTE _ hm hy
        · exact hTE _ hm hy
        · exact H.tgtOld _ hm hnew
      rw [emitCls_out (emitOut_content (κ₀ := κ₀) hy), emitCls_out (emitOut_side (fi := fi) (oJ := oJ)
        (nJ := leafCount J) (c := c) (k := k) hκ), O.join _ _ h (emitOut_content hy) (emitOut_side hκ)]
  | side κ c k =>
    cases b with
    | content f' z => exact absurd h id
    | side κ' c' k' =>
      have hκ : κ = κ₀ := ha
      have hκ' : κ' = κ₀ := hb
      rw [emitCls_out (emitOut_side (fi := fi) (oJ := oJ) (nJ := leafCount J) (c := c) (k := k) hκ),
        emitCls_out (emitOut_side (fi := fi) (oJ := oJ) (nJ := leafCount J) (c := c') (k := k') hκ'),
        O.join _ _ h (emitOut_side hκ) (emitOut_side hκ')]

include H M O hTE in
theorem Record.SwapContent.emit_cls_linked {a b : WPos} (hab : Record.WLinked Cat K s' a b)
    (ha : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) a) :
    emitCls fi oJ (Cat.plusProgram s.program) J olab a = emitCls fi oJ (Cat.plusProgram s.program) J olab b := by
  induction hab with
  | rel a b h => exact H.emit_cls_join M O hTE a b h ha
  | refl => rfl
  | symm a b hab ih =>
    exact (ih (H.newClosed _ _ (Relation.EqvGen.symm _ _ hab) ha)).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    exact (ih₁ ha).trans (ih₂ (H.newClosed _ _ hab ha))

/-- **The end of `E` of an end point of `J`**: a marker moved by `oJ`, or the outer end of a place of the source. -/
def jExt (fi oJ : ℕ) (oEnd : ℕ → WPos) : RunEndPt → WPos
  | .marker o => .content fi (o + oJ, 0)
  | .src k => oEnd k

theorem TwoEnds.of_linked {r : Record} {x x₀ : WPos} (h : Record.TwoEnds Cat K r x₀)
    (hl : Record.WLinked Cat K r x x₀) : Record.TwoEnds Cat K r x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h
  exact ⟨a, b, hab, ha, hb, Relation.EqvGen.trans _ _ _ hl hla, Relation.EqvGen.trans _ _ _ hl hlb,
    fun c hc hlc => hu c hc (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hlc)⟩

include H M O in
theorem Record.SwapContent.jExt_end {q : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J) :
    Record.WEnd Cat K s' (jExt fi oJ oEnd q) := by
  cases q with
  | marker o =>
    obtain ⟨e, he, rfl⟩ := hq
    refine ⟨by rw [H.length]; exact H.fi_lt, (e.1 + oJ, e.2), ?_, rfl⟩
    rw [H.content_fi]; exact M.marker' e he
  | src k => exact O.end_ k hq

include H M O in
theorem Record.SwapContent.jExt_linked {q : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J) {y : ℕ × ℕ}
    (hl : ExprLinked (Cat.plusProgram s.program) J y (q.letter (Cat.plusProgram s.program) J)) :
    Record.WLinked Cat K s' (.content fi (shiftL oJ y)) (jExt fi oJ oEnd q) := by
  have lift : ∀ u v, ExprLinked (Cat.plusProgram s.program) J u v →
      Record.WLinked Cat K s' (.content fi (shiftL oJ u)) (.content fi (shiftL oJ v)) := by
    intro u v h
    have := M.linked u v h
    rw [← H.content_fi, ← H.plusProgram] at this
    exact linkedAt_wLinked Cat K (by rw [H.length]; exact H.fi_lt) this
  cases q with
  | marker o => exact lift _ _ hl
  | src k => exact Relation.EqvGen.trans _ _ _ (lift _ _ hl) (O.link k hq)

include O in
theorem Record.EmitOuter.jExt_inj {q q' : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J)
    (hq' : q'.Valid (Cat.plusProgram s.program) J) (h : jExt fi oJ oEnd q = jExt fi oJ oEnd q') : q = q' := by
  have hin : ∀ o, (∃ e ∈ markers J, e.1 = o) → EmbIn oJ (leafCount J) (o + oJ, 0) := by
    rintro o ⟨e, he, rfl⟩
    have := markers_lt he
    simp only [EmbIn]; omega
  cases q with
  | marker o =>
    cases q' with
    | marker o' =>
      simp only [jExt, WPos.content.injEq, Prod.mk.injEq] at h
      rw [show o = o' by omega]
    | src k' =>
      have hout := O.out k' hq'
      simp only [jExt] at h
      rw [← h] at hout
      exact absurd (hin o hq) hout.2
  | src k =>
    cases q' with
    | marker o' =>
      have hout := O.out k hq
      simp only [jExt] at h
      rw [h] at hout
      exact absurd (hin o' hq') hout.2
    | src k' =>
      simp only [jExt] at h
      have h1 := O.label k hq
      rw [h, O.label k' hq'] at h1
      cases h1; rfl

/-- An end point belongs to the end points of the run of its own letter. -/
theorem jEnds_self {W : WordProgram} {J : CExpr P.R.signature} {q : RunEndPt} (hq : q.Valid W J) :
    jEnds W J (q.letter W J) q := ⟨hq, Relation.EqvGen.refl _⟩

theorem srcAt_mem {W : WordProgram} {J : CExpr P.R.signature} {k : ℕ} (hk : k < (runSrc W J 0).length) :
    ∃ b, (srcAt W J k, b) ∈ runSrc W J 0 := by
  refine ⟨((runSrc W J 0)[k]).2, ?_⟩
  have : srcAt W J k = ((runSrc W J 0)[k]).1 := by
    simp [srcAt, RunEndPt.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [this]; exact List.getElem_mem hk

include H M X O hTE in
/-- **The ends of a created letter of `E` that is a displacement letter of `J`.** -/
theorem Record.SwapContent.jNew_twoEnds {y : ℕ × ℕ} (hy : EmbIn oJ (leafCount J) y)
    (hn : NewM (unshiftL oJ y)) (hl : RunLetter (Cat.plusProgram s.program) J (unshiftL oJ y)) :
    ∃ a b : RunEndPt, a ≠ b ∧ a.Valid (Cat.plusProgram s.program) J ∧ b.Valid (Cat.plusProgram s.program) J ∧
      jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) a ∧ jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) b ∧
      (∀ q, jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) q → q = a ∨ q = b) ∧
      (∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' (.content fi y) c →
        c = jExt fi oJ oEnd a ∨ c = jExt fi oJ oEnd b) ∧
      Record.TwoEnds Cat K s' (.content fi y) := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := X.newRuns _ hl hn
  have hnx : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) (.content fi y) := ⟨rfl, .inr hn⟩
  have hsh : shiftL oJ (unshiftL oJ y) = y := shift_unshift_emb hy
  have huniq : ∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' (.content fi y) c →
      c = jExt fi oJ oEnd a ∨ c = jExt fi oJ oEnd b := by
    intro c hc hlc
    have hcn := H.newClosed _ _ hlc hnx
    have hcls := (H.emit_cls_linked M O hTE hlc hnx).symm
    rw [emitCls_in hy] at hcls
    have pick : ∀ q : RunEndPt, jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) q →
        c = jExt fi oJ oEnd q → c = jExt fi oJ oEnd a ∨ c = jExt fi oJ oEnd b := by
      intro q hq hcq
      rcases hu q hq.1 hq.2 with rfl | rfl
      · exact .inl hcq
      · exact .inr hcq
    rcases emit_new_cases hcn with hout | ⟨z, rfl, hz, -⟩
    · rw [emitCls_out hout] at hcls
      cases hlab : olab c with
      | inr j => rw [hlab] at hcls; cases hcls
      | inl k =>
        rw [hlab] at hcls
        obtain ⟨hk, -⟩ := O.attached c k (.inr hc) hout hlab
        have hce := O.attachEnd c k hc hout hlab
        have hq := jEnds_self (W := Cat.plusProgram s.program) (J := J) (q := .src k) hk
        simp only [Sum.inl.injEq] at hcls
        have : jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.src k) := by
          rw [← hcls]; exact hq
        exact pick _ this hce
    · rw [emitCls_in hz] at hcls
      simp only [Sum.inl.injEq] at hcls
      obtain ⟨-, e, he, hze⟩ := hc
      rw [H.content_fi] at he
      subst hze
      have heJ := M.marker e he hz
      have hq := jEnds_self (W := Cat.plusProgram s.program) (J := J) (q := .marker (e.1 - oJ)) ⟨_, heJ, rfl⟩
      have : jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.marker (e.1 - oJ)) := by
        rw [← hcls]; exact hq
      refine pick _ this ?_
      simp only [jExt]
      have := hz.1; simp only at this
      congr 2; omega
  refine ⟨a, b, hab, ha, hb, ⟨ha, hla⟩, ⟨hb, hlb⟩, fun q hq => hu q hq.1 hq.2, huniq, ?_⟩
  refine ⟨jExt fi oJ oEnd a, jExt fi oJ oEnd b, fun h => hab (O.jExt_inj ha hb h),
    H.jExt_end M O ha, H.jExt_end M O hb, ?_, ?_, huniq⟩
  · have := H.jExt_linked M O ha hla; rwa [hsh] at this
  · have := H.jExt_linked M O hb hlb; rwa [hsh] at this

include X in
/-- The letter of a place of the source of `J` is a created letter of `J`. -/
theorem FormRunsS.attached_jNew {k : ℕ} (hk : k < (runSrc (Cat.plusProgram s.program) J 0).length) :
    EmbIn oJ (leafCount J) (shiftL oJ (srcAt (Cat.plusProgram s.program) J k)) ∧
      NewM (unshiftL oJ (shiftL oJ (srcAt (Cat.plusProgram s.program) J k))) ∧
      RunLetter (Cat.plusProgram s.program) J (unshiftL oJ (shiftL oJ (srcAt (Cat.plusProgram s.program) J k))) := by
  obtain ⟨b, hb⟩ := srcAt_mem (W := Cat.plusProgram s.program) (J := J) hk
  have hlt : (srcAt (Cat.plusProgram s.program) J k).1 < leafCount J := by
    have := letterAt_range (runSrc_letter (ws := Cat.plusProgram s.program) J 0 (_, b) hb)
    simpa using this.2
  rw [unshift_shift_emb]
  exact ⟨embIn_shift hlt, X.newSrc _ ⟨b, hb⟩, runSrc_letter (ws := Cat.plusProgram s.program) J 0 (_, b) hb⟩

include H M X O hTE in
/-- **Every created letter lies on a run with exactly two ends.** -/
theorem Record.SwapContent.emit_newArcs (x : WPos) (hx : Record.WLetter Cat K s' x)
    (hn : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) x) : Record.TwoEnds Cat K s' x := by
  rcases emit_new_cases hn with hout | ⟨y, rfl, hy, hny⟩
  · cases hlab : olab x with
    | inl k =>
      obtain ⟨hk, hl⟩ := O.attached x k (.inl hx) hout hlab
      obtain ⟨hin, hnm, hrl⟩ := X.attached_jNew (oJ := oJ) hk
      obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := H.jNew_twoEnds M X O hTE hin hnm hrl
      exact TwoEnds.of_linked h2 hl
    | inr j =>
      obtain ⟨hne, h1, h2, hl1, hl2⟩ := O.inner x j hx hout hlab
      refine ⟨_, _, hne, h1, h2, hl1, hl2, fun c hc hlc => ?_⟩
      have hcn := H.newClosed _ _ hlc (emit_out_new hout)
      have hcls := (H.emit_cls_linked M O hTE hlc (emit_out_new hout)).symm
      rw [emitCls_out hout, hlab] at hcls
      rcases emit_new_cases hcn with hco | ⟨z, rfl, hz, -⟩
      · rw [emitCls_out hco] at hcls
        cases hl' : olab c with
        | inl k => rw [hl'] at hcls; cases hcls
        | inr j' =>
          rw [hl'] at hcls
          cases hcls
          exact O.innerEnds c j hc hco hl'
      · rw [emitCls_in hz] at hcls; cases hcls
  · have hrl := M.letter y (H.wletter_runLetter hx y rfl) hy
    obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := H.jNew_twoEnds M X O hTE hy hny hrl
    exact h2

/-- **One start on a run with two ends**: when every end on the run of `x` is `a` or `b`, both on it, and an
auxiliary end among them makes exactly one of them a start, the run with an auxiliary end has exactly one start. -/
theorem existsUnique_start_of_two {r : Record} {x a b : WPos}
    (hla : Record.WLinked Cat K r x a) (hlb : Record.WLinked Cat K r x b)
    (hu : ∀ c, Record.WEnd Cat K r c → Record.WLinked Cat K r x c → c = a ∨ c = b)
    (hx : (Record.AuxAt Cat K r a ∨ Record.AuxAt Cat K r b) →
      (Record.StartAt Cat K r a ∧ ¬ Record.StartAt Cat K r b) ∨ (¬ Record.StartAt Cat K r a ∧ Record.StartAt Cat K r b))
    (haux : ∃ c, Record.AuxAt Cat K r c ∧ Record.WLinked Cat K r x c) :
    ∃! c, Record.StartAt Cat K r c ∧ Record.WLinked Cat K r x c := by
  obtain ⟨c, hc, hlc⟩ := haux
  have hab : Record.AuxAt Cat K r a ∨ Record.AuxAt Cat K r b := by
    rcases hu c (Record.AuxAt.wend Cat K hc) hlc with rfl | rfl
    · exact .inl hc
    · exact .inr hc
  rcases hx hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, ⟨h1, hla⟩, fun c' ⟨hc', hlc'⟩ => ?_⟩
    rcases hu c' (Record.StartAt.wend Cat K hc') hlc' with rfl | rfl
    · rfl
    · exact absurd hc' h2
  · refine ⟨b, ⟨h2, hlb⟩, fun c' ⟨hc', hlc'⟩ => ?_⟩
    rcases hu c' (Record.StartAt.wend Cat K hc') hlc' with rfl | rfl
    · exact absurd hc' h1
    · rfl

theorem markerAux_snd_sw {r : Record} (o o' : ℕ) (t : ℕ × (ℕ × Bool)) :
    Record.markerAux Cat K r (o, t) = Record.markerAux Cat K r (o', t) := rfl

include H M in
/-- The auxiliary flag of a marker of `J` placed in `E`. -/
theorem Record.SwapContent.aux_jMarker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers J) :
    Record.AuxAt Cat K s' (.content fi (e.1 + oJ, 0)) ↔ Record.markerAux Cat K s e = true := by
  have heE := M.marker' e he
  constructor
  · rintro (⟨f, y, hfy, -, e', he', hy, hax⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      rw [H.content_fi] at he'
      have : e' = (e.1 + oJ, e.2) := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, markerAux_congr_sw H.program H.exprs] at hax
      exact hax
    · cases h
  · intro hax
    refine .inl ⟨fi, _, rfl, by rw [H.length]; exact H.fi_lt, (e.1 + oJ, e.2), ?_, rfl, ?_⟩
    · rw [H.content_fi]; exact heE
    · rw [markerAux_congr_sw H.program H.exprs]; exact hax

include H M in
/-- The start of a marker of `J` placed in `E`. -/
theorem Record.SwapContent.start_jMarker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers J) :
    Record.StartAt Cat K s' (.content fi (e.1 + oJ, 0)) ↔
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true := by
  have heE := M.marker' e he
  constructor
  · rintro (⟨f, y, hfy, -, e', he', hy, hst⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      rw [H.content_fi] at he'
      have : e' = (e.1 + oJ, e.2) := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, runStarts_congr_sw H.program H.exprs] at hst
      exact hst
    · cases h
  · intro hst
    refine .inl ⟨fi, _, rfl, by rw [H.length]; exact H.fi_lt, (e.1 + oJ, e.2), ?_, rfl, ?_⟩
    · rw [H.content_fi]; exact heE
    · rw [runStarts_congr_sw H.program H.exprs]; exact hst

theorem srcAt_of_mem {W : WordProgram} {J : CExpr P.R.signature} {a : ℕ × ℕ} {b : Bool}
    (h : (a, b) ∈ runSrc W J 0) : ∃ k < (runSrc W J 0).length, srcAt W J k = a := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp h
  refine ⟨k, hk, ?_⟩
  simp [srcAt, RunEndPt.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hke]

include H M X O hTE in
/-- **The starts of the run of a created letter of `J`.** -/
theorem Record.SwapContent.jNew_start (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    {y : ℕ × ℕ} (hy : EmbIn oJ (leafCount J) y) (hn : NewM (unshiftL oJ y))
    (hl : RunLetter (Cat.plusProgram s.program) J (unshiftL oJ y))
    (haux : ∃ c, Record.AuxAt Cat K s' c ∧ Record.WLinked Cat K s' (.content fi y) c) :
    ∃! c, Record.StartAt Cat K s' c ∧ Record.WLinked Cat K s' (.content fi y) c := by
  obtain ⟨a, b, hab, ha, hb, hja, hjb, hjq, hu, ⟨a', b', -, -, -, hla, hlb, hu'⟩⟩ :=
    H.jNew_twoEnds M X O hTE hy hn hl
  have hsh : shiftL oJ (unshiftL oJ y) = y := shift_unshift_emb hy
  have hla' : Record.WLinked Cat K s' (.content fi y) (jExt fi oJ oEnd a) := by
    have := H.jExt_linked M O ha hja.2; rwa [hsh] at this
  have hlb' : Record.WLinked Cat K s' (.content fi y) (jExt fi oJ oEnd b) := by
    have := H.jExt_linked M O hb hjb.2; rwa [hsh] at this
  refine existsUnique_start_of_two hla' hlb' hu ?_ haux
  -- the two end points
  have mk : ∀ {o : ℕ}, RunEndPt.Valid (Cat.plusProgram s.program) J (.marker o) →
      ∃ e ∈ markers J, e.1 = o := fun h => h
  have mixed : ∀ (o k : ℕ), RunEndPt.Valid (Cat.plusProgram s.program) J (.marker o) →
      jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.marker o) →
      k < (runSrc (Cat.plusProgram s.program) J 0).length →
      jEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.src k) →
      (Record.AuxAt Cat K s' (jExt fi oJ oEnd (.marker o)) ∨ Record.AuxAt Cat K s' (jExt fi oJ oEnd (.src k))) →
      (Record.StartAt Cat K s' (jExt fi oJ oEnd (.marker o)) ∧ ¬ Record.StartAt Cat K s' (jExt fi oJ oEnd (.src k))) ∨
        (¬ Record.StartAt Cat K s' (jExt fi oJ oEnd (.marker o)) ∧
          Record.StartAt Cat K s' (jExt fi oJ oEnd (.src k))) := by
    intro o k hvo hjo hk hjk hax
    obtain ⟨e, he, rfl⟩ := mk hvo
    have hlink : ExprLinked (Cat.plusProgram s.program) J (srcAt (Cat.plusProgram s.program) J k) (e.1, 0) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hjk.2) hjo.2
    obtain ⟨hmax, hst⟩ := S.ends k hk e he hlink
    simp only [jExt] at hax ⊢
    rw [H.aux_jMarker M he, O.aux k hk, hmax] at hax
    have hcol : Cat.isColour (srcL k) = false := by
      rcases hax with h | h
      · simpa using h
      · exact h
    rw [H.start_jMarker M he, O.start k hk, hst, hcol]
    cases (srcL k).2 <;> simp
  intro hax
  cases a with
  | marker o =>
    cases b with
    | marker o' =>
      obtain ⟨e₁, he₁, rfl⟩ := mk ha
      obtain ⟨e₂, he₂, rfl⟩ := mk hb
      simp only [jExt]
      rw [H.start_jMarker M he₁, H.start_jMarker M he₂]
      obtain ⟨a₀, ⟨hc, hl₀⟩, hu₀⟩ := X.newStart _ hl hn
      have only : ∀ e ∈ markers J, ExprLinked (Cat.plusProgram s.program) J (unshiftL oJ y) (e.1, 0) →
          e = e₁ ∨ e = e₂ := by
        intro e he hle
        rcases hjq (.marker e.1) ⟨⟨e, he, rfl⟩, hle⟩ with h | h
        · simp only [RunEndPt.marker.injEq] at h; exact .inl (markers_eq_of_fst he he₁ h)
        · simp only [RunEndPt.marker.injEq] at h; exact .inr (markers_eq_of_fst he he₂ h)
      rcases hc with ⟨e, he, rfl, hst⟩ | hsrc
      · rcases only e he hl₀ with rfl | rfl
        · refine .inl ⟨hst, fun h₂ => hab ?_⟩
          have := hu₀ (e₂.1, 0) ⟨.inl ⟨e₂, he₂, rfl, h₂⟩, hjb.2⟩
          simp only [Prod.mk.injEq] at this
          rw [this.1]
        · refine .inr ⟨fun h₁ => hab ?_, hst⟩
          have := hu₀ (e₁.1, 0) ⟨.inl ⟨e₁, he₁, rfl, h₁⟩, hja.2⟩
          simp only [Prod.mk.injEq] at this
          rw [this.1]
      · obtain ⟨k, hk, hka⟩ := srcAt_of_mem hsrc.1
        rcases hjq (.src k) ⟨hk, by rw [show RunEndPt.letter _ J (.src k) = srcAt _ J k from rfl, hka]; exact hl₀⟩
          with h | h <;> cases h
    | src k =>
      exact mixed o k ha hja hb hjb hax
  | src k =>
    cases b with
    | marker o =>
      rcases mixed o k hb hjb ha hja hax.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr ⟨h2, h1⟩
      · exact .inl ⟨h2, h1⟩
    | src k' =>
      have := S.sep k ha k' hb (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hja.2) hjb.2)
      exact absurd (by rw [this]) hab

theorem linked_iff_of_linked {r : Record} {x x₀ : WPos} (hl : Record.WLinked Cat K r x x₀) (a : WPos) :
    Record.WLinked Cat K r x a ↔ Record.WLinked Cat K r x₀ a :=
  ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) h, fun h => Relation.EqvGen.trans _ _ _ hl h⟩

include H M X O hTE in
/-- **A created run with an auxiliary end has exactly one start.** -/
theorem Record.SwapContent.emit_newStarts (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (x : WPos) (hx : Record.WLetter Cat K s' x) (hn : swapNew fi κ₀ (embNew oJ (leafCount J) NewM) x)
    (haux : (∃ f y, f < s'.faces.length ∧ Record.WAuxEnd Cat K s' f y ∧ Record.WLinked Cat K s' x (.content f y)) ∨
      (∃ κ k, Record.WSideAux Cat s' κ k ∧ Record.WLinked Cat K s' x (.side κ 2 k))) :
    ∃! a, ((∃ f y, a = .content f y ∧ f < s'.faces.length ∧ Record.WStart Cat K s' f y) ∨
      (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat s' κ k)) ∧ Record.WLinked Cat K s' x a := by
  have haux' : ∃ c, Record.AuxAt Cat K s' c ∧ Record.WLinked Cat K s' x c := by
    rcases haux with ⟨f, y, hf, ha, hl⟩ | ⟨κ, k, ha, hl⟩
    · exact ⟨_, .inl ⟨f, y, rfl, hf, ha⟩, hl⟩
    · exact ⟨_, .inr ⟨κ, k, rfl, ha⟩, hl⟩
  show ∃! a, Record.StartAt Cat K s' a ∧ Record.WLinked Cat K s' x a
  rcases emit_new_cases hn with hout | ⟨y, rfl, hy, hny⟩
  · cases hlab : olab x with
    | inl k =>
      obtain ⟨hk, hl⟩ := O.attached x k (.inl hx) hout hlab
      obtain ⟨hin, hnm, hrl⟩ := X.attached_jNew (oJ := oJ) hk
      have hiff := linked_iff_of_linked hl
      obtain ⟨c, hc, hlc⟩ := haux'
      obtain ⟨a, ⟨ha, hla⟩, hua⟩ := H.jNew_start M X O hTE S hin hnm hrl ⟨c, hc, (hiff c).mp hlc⟩
      exact ⟨a, ⟨ha, (hiff a).mpr hla⟩, fun a' ⟨ha', hla'⟩ => hua a' ⟨ha', (hiff a').mp hla'⟩⟩
    | inr j =>
      obtain ⟨-, -, -, hl1, hl2⟩ := O.inner x j hx hout hlab
      have hu : ∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' x c → c = iEnd₁ j ∨ c = iEnd₂ j := by
        intro c hc hlc
        have hcn := H.newClosed _ _ hlc (emit_out_new hout)
        have hcls := (H.emit_cls_linked M O hTE hlc (emit_out_new hout)).symm
        rw [emitCls_out hout, hlab] at hcls
        rcases emit_new_cases hcn with hco | ⟨z, rfl, hz, -⟩
        · rw [emitCls_out hco] at hcls
          cases hl' : olab c with
          | inl k => rw [hl'] at hcls; cases hcls
          | inr j' =>
            rw [hl'] at hcls
            cases hcls
            exact O.innerEnds c j hc hco hl'
        · rw [emitCls_in hz] at hcls; cases hcls
      exact existsUnique_start_of_two hl1 hl2 hu (O.innerStart x j hx hout hlab) haux'
  · exact H.jNew_start M X O hTE S hy hny (M.letter y (H.wletter_runLetter hx y rfl) hy) haux'

end Arcs

end SymPlGH.Paper.Section14Record
