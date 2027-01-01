module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitExpr
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveSub

/-!
# The created runs around a map placed in a content (Lemma 14.39(d): an addition)

Let the content `E` of the face `fi` of the record `s'` hold the expression `J` after `oJ` leaves (`ExprEmbed`), and
let `New` be a set of letters of the diagram of `s'` closed under the joins, whose letters inside `J` are the letters
`NewM` of `J` (`Record.EmbedNew`); the targets of `E` inside `J` are not in `NewM`. The letters of `New` outside `J`
(`addOut`) are attached to the places of the source of `J` or lie on runs of their own (`Record.AddOuter`): each place
`k` of the source of `J` has an outer end `oEnd k` on the run of its letter, carrying the `k`-th source letter, with
its auxiliary flag and its start; a run of its own has two ends and, with an auxiliary end, one start.

When the letters `NewM` of `J` have the runs of the displacement letters of a stored form (`FormRunsX`) and the
ends of the runs through the source of `J` are those of a map of a stored form (`Record.FormSrcEnds`), every letter of
`New` lies on a run with exactly two ends (`Record.EmbedNew.newArcs`) and, with an auxiliary end, exactly one start
(`Record.EmbedNew.newStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **A set of created letters around a map placed in a content** (see the head of the file). -/
structure Record.EmbedNew (s s' : Record) (fi oJ : ℕ) (E J : CExpr P.R.signature) (NewM : ℕ × ℕ → Prop)
    (New : WPos → Prop) : Prop where
  program : s'.program = s.program
  exprs : s'.exprs = s.exprs
  fi_lt : fi < s'.faces.length
  content : Record.nodeTagged Cat K s' (Record.faceContent s' fi) = E
  embed : ExprEmbed (Cat.plusProgram s.program) E J oJ
  newJoin : ∀ a b, Record.WJoin Cat K s' a b → (New a ↔ New b)
  newIn : ∀ y, EmbIn oJ (leafCount J) y → (New (.content fi y) ↔ NewM (unshiftL oJ y))
  tgtOld : ∀ vb ∈ runTgt (Cat.plusProgram s.program) E 0, EmbIn oJ (leafCount J) vb.1 → ¬ NewM (unshiftL oJ vb.1)

/-- **The created letters outside the placed map.** -/
def addOut (New : WPos → Prop) (fi oJ nJ : ℕ) (x : WPos) : Prop :=
  New x ∧ ∀ y, x = .content fi y → ¬ EmbIn oJ nJ y

/-- The letter at the place `k` of the source of an expression. -/
def addSrcAt {n : ℕ} {S : CouponSignature n} (W : WordProgram) (J : CExpr S) (k : ℕ) : ℕ × ℕ :=
  RunEndPt.letter W J (.src k)

variable (Cat K) in
/-- **The created letters outside the placed map**: attached to the places of its source, or on runs of their own
(see the head of the file). -/
structure Record.AddOuter (s' : Record) (New : WPos → Prop) (fi oJ : ℕ) (W : WordProgram) (J : CExpr P.R.signature)
    (srcL : ℕ → Letter) (oEnd : ℕ → WPos) (olab : WPos → ℕ ⊕ ℕ) (iEnd₁ iEnd₂ : ℕ → WPos) : Prop where
  end_ : ∀ k < (runSrc W J 0).length, Record.WEnd Cat K s' (oEnd k)
  out : ∀ k < (runSrc W J 0).length, addOut New fi oJ (leafCount J) (oEnd k)
  label : ∀ k < (runSrc W J 0).length, olab (oEnd k) = .inl k
  link : ∀ k < (runSrc W J 0).length, Record.WLinked Cat K s' (.content fi (shiftL oJ (addSrcAt W J k))) (oEnd k)
  join : ∀ a b, Record.WJoin Cat K s' a b → addOut New fi oJ (leafCount J) a →
    addOut New fi oJ (leafCount J) b → olab a = olab b
  joinJ : ∀ a y, addOut New fi oJ (leafCount J) a → EmbIn oJ (leafCount J) y →
    (Record.WJoin Cat K s' a (.content fi y) ∨ Record.WJoin Cat K s' (.content fi y) a) →
    ∃ k < (runSrc W J 0).length, unshiftL oJ y = addSrcAt W J k ∧ olab a = .inl k
  attached : ∀ x k, Record.WLetter Cat K s' x → addOut New fi oJ (leafCount J) x → olab x = .inl k →
    k < (runSrc W J 0).length ∧ Record.WLinked Cat K s' x (.content fi (shiftL oJ (addSrcAt W J k)))
  attachEnd : ∀ c k, Record.WEnd Cat K s' c → addOut New fi oJ (leafCount J) c → olab c = .inl k →
    k < (runSrc W J 0).length ∧ c = oEnd k
  inner : ∀ x j, Record.WLetter Cat K s' x → addOut New fi oJ (leafCount J) x → olab x = .inr j →
    iEnd₁ j ≠ iEnd₂ j ∧ Record.WEnd Cat K s' (iEnd₁ j) ∧ Record.WEnd Cat K s' (iEnd₂ j) ∧
      Record.WLinked Cat K s' x (iEnd₁ j) ∧ Record.WLinked Cat K s' x (iEnd₂ j)
  innerEnds : ∀ c j, Record.WEnd Cat K s' c → addOut New fi oJ (leafCount J) c → olab c = .inr j →
    c = iEnd₁ j ∨ c = iEnd₂ j
  innerStart : ∀ x j, Record.WLetter Cat K s' x → addOut New fi oJ (leafCount J) x → olab x = .inr j →
    (Record.AuxAt Cat K s' (iEnd₁ j) ∨ Record.AuxAt Cat K s' (iEnd₂ j)) →
    (Record.StartAt Cat K s' (iEnd₁ j) ∧ ¬ Record.StartAt Cat K s' (iEnd₂ j)) ∨
      (¬ Record.StartAt Cat K s' (iEnd₁ j) ∧ Record.StartAt Cat K s' (iEnd₂ j))
  aux : ∀ k < (runSrc W J 0).length, Record.AuxAt Cat K s' (oEnd k) ↔ Cat.isColour (srcL k) = false
  start : ∀ k < (runSrc W J 0).length,
    Record.StartAt Cat K s' (oEnd k) ↔ ((srcL k).2 = false ∧ Cat.isColour (srcL k) = false)

/-- The end points of the run of `J` through a letter. -/
def addJEnds (W : WordProgram) (J : CExpr P.R.signature) (y : ℕ × ℕ) (q : RunEndPt) : Prop :=
  q.Valid W J ∧ ExprLinked W J y (q.letter W J)

/-- **The class of a created letter**: the end points of its run in `J`, or the run of its own. -/
def addCls (fi oJ : ℕ) (W : WordProgram) (J : CExpr P.R.signature) (olab : WPos → ℕ ⊕ ℕ) (x : WPos) :
    (RunEndPt → Prop) ⊕ ℕ :=
  match x with
  | .content f y =>
    if f = fi ∧ EmbIn oJ (leafCount J) y then .inl (addJEnds W J (unshiftL oJ y))
    else match olab x with
      | .inl k => .inl (addJEnds W J (addSrcAt W J k))
      | .inr j => .inr j
  | .side _ _ _ =>
    match olab x with
    | .inl k => .inl (addJEnds W J (addSrcAt W J k))
    | .inr j => .inr j

theorem addJEnds_congr {W : WordProgram} {J : CExpr P.R.signature} {y y' : ℕ × ℕ} (h : ExprLinked W J y y') :
    addJEnds W J y = addJEnds W J y' := by
  funext q
  exact propext ⟨fun ⟨hv, hl⟩ => ⟨hv, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hl⟩,
    fun ⟨hv, hl⟩ => ⟨hv, Relation.EqvGen.trans _ _ _ h hl⟩⟩

theorem addCls_out {New : WPos → Prop} {fi oJ : ℕ} {W : WordProgram} {J : CExpr P.R.signature}
    {olab : WPos → ℕ ⊕ ℕ} {x : WPos} (hx : addOut New fi oJ (leafCount J) x) :
    addCls fi oJ W J olab x = match olab x with
      | .inl k => .inl (addJEnds W J (addSrcAt W J k))
      | .inr j => .inr j := by
  cases x with
  | content f y =>
    by_cases hf : f = fi
    · subst hf
      have hy := hx.2 y rfl
      simp only [addCls, hy, and_false, ite_false]
    · simp only [addCls, hf, false_and, ite_false]
  | side κ c k => rfl

theorem addCls_in {fi oJ : ℕ} {W : WordProgram} {J : CExpr P.R.signature} {olab : WPos → ℕ ⊕ ℕ} {y : ℕ × ℕ}
    (hy : EmbIn oJ (leafCount J) y) :
    addCls fi oJ W J olab (.content fi y) = .inl (addJEnds W J (unshiftL oJ y)) := by
  simp only [addCls, hy, and_self, ite_true]

/-- **The end of `E` of an end point of `J`**: a marker moved by `oJ`, or the outer end of a place of the source. -/
def addJExt (fi oJ : ℕ) (oEnd : ℕ → WPos) : RunEndPt → WPos
  | .marker o => .content fi (o + oJ, 0)
  | .src k => oEnd k

theorem TwoEnds.of_linked_add {r : Record} {x x₀ : WPos} (h : Record.TwoEnds Cat K r x₀)
    (hl : Record.WLinked Cat K r x x₀) : Record.TwoEnds Cat K r x := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h
  exact ⟨a, b, hab, ha, hb, Relation.EqvGen.trans _ _ _ hl hla, Relation.EqvGen.trans _ _ _ hl hlb,
    fun c hc hlc => hu c hc (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hlc)⟩

theorem addJEnds_self {W : WordProgram} {J : CExpr P.R.signature} {q : RunEndPt} (hq : q.Valid W J) :
    addJEnds W J (q.letter W J) q := ⟨hq, Relation.EqvGen.refl _⟩

theorem addSrcAt_mem {n : ℕ} {S : CouponSignature n} {W : WordProgram} {J : CExpr S} {k : ℕ} (hk : k < (runSrc W J 0).length) :
    ∃ b, (addSrcAt W J k, b) ∈ runSrc W J 0 := by
  refine ⟨((runSrc W J 0)[k]).2, ?_⟩
  have : addSrcAt W J k = ((runSrc W J 0)[k]).1 := by
    simp [addSrcAt, RunEndPt.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [this]; exact List.getElem_mem hk

theorem addSrcAt_of_mem {n : ℕ} {S : CouponSignature n} {W : WordProgram} {J : CExpr S} {a : ℕ × ℕ} {b : Bool}
    (h : (a, b) ∈ runSrc W J 0) : ∃ k < (runSrc W J 0).length, addSrcAt W J k = a := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp h
  refine ⟨k, hk, ?_⟩
  simp [addSrcAt, RunEndPt.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hke]

theorem addSrcAt_getElem? {n : ℕ} {S : CouponSignature n} {W : WordProgram} {J : CExpr S} {k : ℕ} (hk : k < (runSrc W J 0).length) :
    ∃ b, (runSrc W J 0)[k]? = some (addSrcAt W J k, b) := by
  refine ⟨((runSrc W J 0)[k]).2, ?_⟩
  simp [addSrcAt, RunEndPt.letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- **One start on a run with two ends.** -/
theorem existsUnique_start_of_two_add {r : Record} {x a b : WPos}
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

theorem linked_iff_of_linked_add {r : Record} {x x₀ : WPos} (hl : Record.WLinked Cat K r x x₀) (a : WPos) :
    Record.WLinked Cat K r x a ↔ Record.WLinked Cat K r x₀ a :=
  ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) h, fun h => Relation.EqvGen.trans _ _ _ hl h⟩

section Arcs

variable {s s' : Record} {fi oJ : ℕ} {E J C : CExpr P.R.signature} {NewM NewC : ℕ × ℕ → Prop} {New : WPos → Prop}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
  {srcL : ℕ → Letter} {oEnd : ℕ → WPos} {olab : WPos → ℕ ⊕ ℕ} {iEnd₁ iEnd₂ : ℕ → WPos}
  (H : Record.EmbedNew Cat K s s' fi oJ E J NewM New)
  (X : FormRunsX Cat K s J C back fwd bBack bFwd NewM NewC)
  (O : Record.AddOuter Cat K s' New fi oJ (Cat.plusProgram s.program) J srcL oEnd olab iEnd₁ iEnd₂)

include H

theorem Record.EmbedNew.plusW : Cat.plusProgram s'.program = Cat.plusProgram s.program := by rw [H.program]

theorem Record.EmbedNew.newIff {a b : WPos} (hab : Record.WLinked Cat K s' a b) : New a ↔ New b := by
  induction hab with
  | rel a b h => exact H.newJoin a b h
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Record.EmbedNew.newClosed {a b : WPos} (hab : Record.WLinked Cat K s' a b) (ha : New a) : New b :=
  (H.newIff hab).mp ha

theorem Record.EmbedNew.new_cases {x : WPos} (h : New x) :
    addOut New fi oJ (leafCount J) x ∨ ∃ y, x = .content fi y ∧ EmbIn oJ (leafCount J) y ∧ NewM (unshiftL oJ y) := by
  by_cases hin : ∃ y, x = .content fi y ∧ EmbIn oJ (leafCount J) y
  · obtain ⟨y, rfl, hy⟩ := hin
    exact .inr ⟨y, rfl, hy, (H.newIn y hy).mp h⟩
  · refine .inl ⟨h, fun y hy hy' => hin ⟨y, hy, hy'⟩⟩

omit H in
theorem addOut_new {x : WPos} (h : addOut New fi oJ (leafCount J) x) : New x := h.1

omit H in
theorem addOut_side {κ c k : ℕ} (h : New (.side κ c k)) : addOut New fi oJ (leafCount J) (.side κ c k) :=
  ⟨h, fun y hy => by cases hy⟩

omit H in
theorem addOut_content_ne {f : ℕ} {y : ℕ × ℕ} (hf : f ≠ fi) (h : New (.content f y)) :
    addOut New fi oJ (leafCount J) (.content f y) :=
  ⟨h, fun y' hy => by cases hy; exact absurd rfl hf⟩

omit H in
theorem addOut_content_out {y : ℕ × ℕ} (hy : ¬ EmbIn oJ (leafCount J) y) (h : New (.content fi y)) :
    addOut New fi oJ (leafCount J) (.content fi y) :=
  ⟨h, fun y' he => by cases he; exact hy⟩

include O in
theorem Record.EmbedNew.cls_join (a b : WPos) (h : Record.WJoin Cat K s' a b) (ha : New a) :
    addCls fi oJ (Cat.plusProgram s.program) J olab a = addCls fi oJ (Cat.plusProgram s.program) J olab b := by
  have hb := (H.newJoin a b h).mp ha
  cases a with
  | content f y =>
    cases b with
    | content f' z =>
      have hj := h
      obtain ⟨rfl, -, φ, hj⟩ := hj
      by_cases hf : f = fi
      · subst hf
        rw [H.plusW, H.content] at hj
        rcases H.embed.joins y z φ hj with ⟨hy, hz, hjj⟩ | ⟨hy, hz⟩ | ⟨hy, hz, -⟩ | ⟨hy, hz, -⟩
        · rw [addCls_in hy, addCls_in hz, addJEnds_congr (Relation.EqvGen.rel _ _ ⟨φ, hjj⟩)]
        · rw [addCls_out (addOut_content_out hy ha), addCls_out (addOut_content_out hz hb),
            O.join _ _ h (addOut_content_out hy ha) (addOut_content_out hz hb)]
        · obtain ⟨k, -, hk, hl⟩ := O.joinJ _ z (addOut_content_out hy ha) hz (.inl h)
          rw [addCls_out (addOut_content_out hy ha), addCls_in hz, hl, hk]
        · obtain ⟨k, -, hk, hl⟩ := O.joinJ _ y (addOut_content_out hz hb) hy (.inr h)
          rw [addCls_out (addOut_content_out hz hb), addCls_in hy, hl, hk]
      · rw [addCls_out (addOut_content_ne hf ha), addCls_out (addOut_content_ne hf hb),
          O.join _ _ h (addOut_content_ne hf ha) (addOut_content_ne hf hb)]
    | side κ c k =>
      have hout : addOut New fi oJ (leafCount J) (.content f y) := by
        refine ⟨ha, fun y' hy' hin => ?_⟩
        cases hy'
        obtain ⟨-, j, b', hx, -⟩ := h
        rw [H.plusW, H.content] at hx
        exact H.tgtOld _ (List.mem_of_getElem? hx) hin ((H.newIn y hin).mp ha)
      rw [addCls_out hout, addCls_out (addOut_side hb), O.join _ _ h hout (addOut_side hb)]
  | side κ c k =>
    cases b with
    | content f' z => exact absurd h id
    | side κ' c' k' =>
      rw [addCls_out (addOut_side ha), addCls_out (addOut_side hb), O.join _ _ h (addOut_side ha) (addOut_side hb)]

include O in
theorem Record.EmbedNew.cls_linked {a b : WPos} (hab : Record.WLinked Cat K s' a b) (ha : New a) :
    addCls fi oJ (Cat.plusProgram s.program) J olab a = addCls fi oJ (Cat.plusProgram s.program) J olab b := by
  induction hab with
  | rel a b h => exact H.cls_join O a b h ha
  | refl => rfl
  | symm a b hab ih => exact (ih (H.newClosed (Relation.EqvGen.symm _ _ hab) ha)).symm
  | trans a b c hab hbc ih₁ ih₂ => exact (ih₁ ha).trans (ih₂ (H.newClosed hab ha))

include O in
theorem Record.EmbedNew.jExt_end {q : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J) :
    Record.WEnd Cat K s' (addJExt fi oJ oEnd q) := by
  cases q with
  | marker o =>
    obtain ⟨e, he, rfl⟩ := hq
    refine ⟨H.fi_lt, (e.1 + oJ, e.2), ?_, rfl⟩
    rw [H.content]; exact H.embed.marker' e he
  | src k => exact O.end_ k hq

theorem Record.EmbedNew.lift {u v : ℕ × ℕ} (h : ExprLinked (Cat.plusProgram s.program) J u v) :
    Record.WLinked Cat K s' (.content fi (shiftL oJ u)) (.content fi (shiftL oJ v)) := by
  have := H.embed.linked u v h
  rw [← H.content, ← H.plusW] at this
  exact linkedAt_wLinked Cat K H.fi_lt this

include O in
theorem Record.EmbedNew.jExt_linked {q : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J) {y : ℕ × ℕ}
    (hl : ExprLinked (Cat.plusProgram s.program) J y (q.letter (Cat.plusProgram s.program) J)) :
    Record.WLinked Cat K s' (.content fi (shiftL oJ y)) (addJExt fi oJ oEnd q) := by
  cases q with
  | marker o => exact H.lift hl
  | src k => exact Relation.EqvGen.trans _ _ _ (H.lift hl) (O.link k hq)

omit H in
include O in
theorem Record.AddOuter.jExt_inj {q q' : RunEndPt} (hq : q.Valid (Cat.plusProgram s.program) J)
    (hq' : q'.Valid (Cat.plusProgram s.program) J) (h : addJExt fi oJ oEnd q = addJExt fi oJ oEnd q') : q = q' := by
  have hin : ∀ o, (∃ e ∈ markers J, e.1 = o) → EmbIn oJ (leafCount J) (o + oJ, 0) := by
    rintro o ⟨e, he, rfl⟩
    have := markers_lt he
    simp only [EmbIn]; omega
  cases q with
  | marker o =>
    cases q' with
    | marker o' =>
      simp only [addJExt, WPos.content.injEq, Prod.mk.injEq] at h
      rw [show o = o' by omega]
    | src k' =>
      have hout := O.out k' hq'
      simp only [addJExt] at h
      rw [← h] at hout
      exact absurd (hin o hq) (hout.2 _ rfl)
  | src k =>
    cases q' with
    | marker o' =>
      have hout := O.out k hq
      simp only [addJExt] at h
      rw [h] at hout
      exact absurd (hin o' hq') (hout.2 _ rfl)
    | src k' =>
      simp only [addJExt] at h
      have h1 := O.label k hq
      rw [h, O.label k' hq'] at h1
      cases h1; rfl

include X O in
/-- **The ends of a created letter of `J`.** -/
theorem Record.EmbedNew.jNew_twoEnds {y : ℕ × ℕ} (hy : EmbIn oJ (leafCount J) y)
    (hn : NewM (unshiftL oJ y)) (hl : RunLetter (Cat.plusProgram s.program) J (unshiftL oJ y)) :
    ∃ a b : RunEndPt, a ≠ b ∧ a.Valid (Cat.plusProgram s.program) J ∧ b.Valid (Cat.plusProgram s.program) J ∧
      addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) a ∧ addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) b ∧
      (∀ q, addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) q → q = a ∨ q = b) ∧
      (∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' (.content fi y) c →
        c = addJExt fi oJ oEnd a ∨ c = addJExt fi oJ oEnd b) ∧
      Record.TwoEnds Cat K s' (.content fi y) := by
  obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := X.newRuns _ hl hn
  have hnx : New (.content fi y) := (H.newIn y hy).mpr hn
  have hsh : shiftL oJ (unshiftL oJ y) = y := shift_unshift_emb hy
  have huniq : ∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' (.content fi y) c →
      c = addJExt fi oJ oEnd a ∨ c = addJExt fi oJ oEnd b := by
    intro c hc hlc
    have hcn := H.newClosed hlc hnx
    have hcls := (H.cls_linked O hlc hnx).symm
    rw [addCls_in hy] at hcls
    have pick : ∀ q : RunEndPt, addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) q →
        c = addJExt fi oJ oEnd q → c = addJExt fi oJ oEnd a ∨ c = addJExt fi oJ oEnd b := by
      intro q hq hcq
      rcases hu q hq.1 hq.2 with rfl | rfl
      · exact .inl hcq
      · exact .inr hcq
    rcases H.new_cases hcn with hout | ⟨z, rfl, hz, -⟩
    · rw [addCls_out hout] at hcls
      cases hlab : olab c with
      | inr j => rw [hlab] at hcls; cases hcls
      | inl k =>
        rw [hlab] at hcls
        obtain ⟨hk, hce⟩ := O.attachEnd c k hc hout hlab
        have hq := addJEnds_self (W := Cat.plusProgram s.program) (J := J) (q := .src k) hk
        simp only [Sum.inl.injEq] at hcls
        have : addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.src k) := by
          rw [← hcls]; exact hq
        exact pick _ this hce
    · rw [addCls_in hz] at hcls
      simp only [Sum.inl.injEq] at hcls
      obtain ⟨-, e, he, hze⟩ := hc
      rw [H.content] at he
      subst hze
      have heJ := H.embed.marker e he hz
      have hq := addJEnds_self (W := Cat.plusProgram s.program) (J := J) (q := .marker (e.1 - oJ)) ⟨_, heJ, rfl⟩
      have : addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.marker (e.1 - oJ)) := by
        rw [← hcls]; exact hq
      refine pick _ this ?_
      simp only [addJExt]
      have := hz.1; simp only at this
      congr 2; omega
  refine ⟨a, b, hab, ha, hb, ⟨ha, hla⟩, ⟨hb, hlb⟩, fun q hq => hu q hq.1 hq.2, huniq, ?_⟩
  refine ⟨addJExt fi oJ oEnd a, addJExt fi oJ oEnd b, fun h => hab (O.jExt_inj ha hb h),
    H.jExt_end O ha, H.jExt_end O hb, ?_, ?_, huniq⟩
  · have := H.jExt_linked O ha hla; rwa [hsh] at this
  · have := H.jExt_linked O hb hlb; rwa [hsh] at this

omit H in
include X in
/-- The letter of a place of the source of `J` is a created letter of `J`. -/
theorem FormRunsX.attached_jNew_add {k : ℕ} (hk : k < (runSrc (Cat.plusProgram s.program) J 0).length) :
    EmbIn oJ (leafCount J) (shiftL oJ (addSrcAt (Cat.plusProgram s.program) J k)) ∧
      NewM (unshiftL oJ (shiftL oJ (addSrcAt (Cat.plusProgram s.program) J k))) ∧
      RunLetter (Cat.plusProgram s.program) J (unshiftL oJ (shiftL oJ (addSrcAt (Cat.plusProgram s.program) J k))) := by
  obtain ⟨b, hb⟩ := addSrcAt_mem (W := Cat.plusProgram s.program) (J := J) hk
  have hlt : (addSrcAt (Cat.plusProgram s.program) J k).1 < leafCount J := by
    have := letterAt_range (runSrc_letter (ws := Cat.plusProgram s.program) J 0 (_, b) hb)
    simpa using this.2
  rw [unshift_shift_emb]
  exact ⟨embIn_shift hlt, X.newSrc _ ⟨b, hb⟩, runSrc_letter (ws := Cat.plusProgram s.program) J 0 (_, b) hb⟩

theorem Record.EmbedNew.runLetter {y : ℕ × ℕ} (hx : Record.WLetter Cat K s' (.content fi y)) :
    RunLetter (Cat.plusProgram s.program) E y := by
  have := hx.2; rw [H.content, H.plusW] at this; exact this

include X O in
/-- **Every created letter lies on a run with exactly two ends.** -/
theorem Record.EmbedNew.newArcs (x : WPos) (hx : Record.WLetter Cat K s' x) (hn : New x) :
    Record.TwoEnds Cat K s' x := by
  rcases H.new_cases hn with hout | ⟨y, rfl, hy, hny⟩
  · cases hlab : olab x with
    | inl k =>
      obtain ⟨hk, hl⟩ := O.attached x k hx hout hlab
      obtain ⟨hin, hnm, hrl⟩ := X.attached_jNew_add (oJ := oJ) hk
      obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := H.jNew_twoEnds X O hin hnm hrl
      exact TwoEnds.of_linked_add h2 hl
    | inr j =>
      obtain ⟨hne, h1, h2, hl1, hl2⟩ := O.inner x j hx hout hlab
      refine ⟨_, _, hne, h1, h2, hl1, hl2, fun c hc hlc => ?_⟩
      have hcn := H.newClosed hlc hn
      have hcls := (H.cls_linked O hlc hn).symm
      rw [addCls_out hout, hlab] at hcls
      rcases H.new_cases hcn with hco | ⟨z, rfl, hz, -⟩
      · rw [addCls_out hco] at hcls
        cases hl' : olab c with
        | inl k => rw [hl'] at hcls; cases hcls
        | inr j' =>
          rw [hl'] at hcls
          cases hcls
          exact O.innerEnds c j hc hco hl'
      · rw [addCls_in hz] at hcls; cases hcls
  · have hrl := H.embed.letter y (H.runLetter hx) hy
    obtain ⟨-, -, -, -, -, -, -, -, -, h2⟩ := H.jNew_twoEnds X O hy hny hrl
    exact h2

/-- The auxiliary flag of a marker of `J` placed in `E`. -/
theorem Record.EmbedNew.aux_jMarker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers J) :
    Record.AuxAt Cat K s' (.content fi (e.1 + oJ, 0)) ↔ Record.markerAux Cat K s e = true := by
  have heE := H.embed.marker' e he
  constructor
  · rintro (⟨f, y, hfy, -, e', he', hy, hax⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      rw [H.content] at he'
      have : e' = (e.1 + oJ, e.2) := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, markerAux_congr_sw H.program H.exprs] at hax
      exact hax
    · cases h
  · intro hax
    refine .inl ⟨fi, _, rfl, H.fi_lt, (e.1 + oJ, e.2), ?_, rfl, ?_⟩
    · rw [H.content]; exact heE
    · rw [markerAux_congr_sw H.program H.exprs]; exact hax

/-- The start of a marker of `J` placed in `E`. -/
theorem Record.EmbedNew.start_jMarker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers J) :
    Record.StartAt Cat K s' (.content fi (e.1 + oJ, 0)) ↔
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true := by
  have heE := H.embed.marker' e he
  constructor
  · rintro (⟨f, y, hfy, -, e', he', hy, hst⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      rw [H.content] at he'
      have : e' = (e.1 + oJ, e.2) := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, runStarts_congr_sw H.program H.exprs] at hst
      exact hst
    · cases h
  · intro hst
    refine .inl ⟨fi, _, rfl, H.fi_lt, (e.1 + oJ, e.2), ?_, rfl, ?_⟩
    · rw [H.content]; exact heE
    · rw [runStarts_congr_sw H.program H.exprs]; exact hst

/-- **The ends of the runs through the source of `J`**, as `Record.FormSrcEnds` gives them for the letters `srcL` of
its source. -/
def AddSrcEnds (s : Record) (W : WordProgram) (J : CExpr P.R.signature) (srcL : ℕ → Letter) : Prop :=
  (∀ k < (runSrc W J 0).length, ∀ e ∈ markers J, ExprLinked W J (addSrcAt W J k) (e.1, 0) →
    Record.markerAux Cat K s e = !Cat.isColour (srcL k) ∧
      Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        ((srcL k).2 && !Cat.isColour (srcL k))) ∧
  (∀ k < (runSrc W J 0).length, ∀ k' < (runSrc W J 0).length,
    ExprLinked W J (addSrcAt W J k) (addSrcAt W J k') → k = k')

include X O in
/-- **The starts of the run of a created letter of `J`.** -/
theorem Record.EmbedNew.jNew_start (S : AddSrcEnds (Cat := Cat) (K := K) s (Cat.plusProgram s.program) J srcL)
    {y : ℕ × ℕ} (hy : EmbIn oJ (leafCount J) y) (hn : NewM (unshiftL oJ y))
    (hl : RunLetter (Cat.plusProgram s.program) J (unshiftL oJ y))
    (haux : ∃ c, Record.AuxAt Cat K s' c ∧ Record.WLinked Cat K s' (.content fi y) c) :
    ∃! c, Record.StartAt Cat K s' c ∧ Record.WLinked Cat K s' (.content fi y) c := by
  obtain ⟨a, b, hab, ha, hb, hja, hjb, hjq, hu, -⟩ := H.jNew_twoEnds X O hy hn hl
  have hsh : shiftL oJ (unshiftL oJ y) = y := shift_unshift_emb hy
  have hla' : Record.WLinked Cat K s' (.content fi y) (addJExt fi oJ oEnd a) := by
    have := H.jExt_linked O ha hja.2; rwa [hsh] at this
  have hlb' : Record.WLinked Cat K s' (.content fi y) (addJExt fi oJ oEnd b) := by
    have := H.jExt_linked O hb hjb.2; rwa [hsh] at this
  refine existsUnique_start_of_two_add hla' hlb' hu ?_ haux
  have mk : ∀ {o : ℕ}, RunEndPt.Valid (Cat.plusProgram s.program) J (.marker o) →
      ∃ e ∈ markers J, e.1 = o := fun h => h
  have mixed : ∀ (o k : ℕ), RunEndPt.Valid (Cat.plusProgram s.program) J (.marker o) →
      addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.marker o) →
      k < (runSrc (Cat.plusProgram s.program) J 0).length →
      addJEnds (Cat.plusProgram s.program) J (unshiftL oJ y) (.src k) →
      (Record.AuxAt Cat K s' (addJExt fi oJ oEnd (.marker o)) ∨ Record.AuxAt Cat K s' (addJExt fi oJ oEnd (.src k))) →
      (Record.StartAt Cat K s' (addJExt fi oJ oEnd (.marker o)) ∧
          ¬ Record.StartAt Cat K s' (addJExt fi oJ oEnd (.src k))) ∨
        (¬ Record.StartAt Cat K s' (addJExt fi oJ oEnd (.marker o)) ∧
          Record.StartAt Cat K s' (addJExt fi oJ oEnd (.src k))) := by
    intro o k hvo hjo hk hjk hax
    obtain ⟨e, he, rfl⟩ := mk hvo
    have hlink : ExprLinked (Cat.plusProgram s.program) J (addSrcAt (Cat.plusProgram s.program) J k) (e.1, 0) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hjk.2) hjo.2
    obtain ⟨hmax, hst⟩ := S.1 k hk e he hlink
    simp only [addJExt] at hax ⊢
    rw [H.aux_jMarker he, O.aux k hk, hmax] at hax
    have hcol : Cat.isColour (srcL k) = false := by
      rcases hax with h | h
      · simpa using h
      · exact h
    rw [H.start_jMarker he, O.start k hk, hst, hcol]
    cases (srcL k).2 <;> simp
  intro hax
  cases a with
  | marker o =>
    cases b with
    | marker o' =>
      obtain ⟨e₁, he₁, rfl⟩ := mk ha
      obtain ⟨e₂, he₂, rfl⟩ := mk hb
      simp only [addJExt]
      rw [H.start_jMarker he₁, H.start_jMarker he₂]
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
      · obtain ⟨k, hk, hka⟩ := addSrcAt_of_mem hsrc.1
        rcases hjq (.src k) ⟨hk, by rw [show RunEndPt.letter _ J (.src k) = addSrcAt _ J k from rfl, hka]; exact hl₀⟩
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
      have := S.2 k ha k' hb (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hja.2) hjb.2)
      exact absurd (by rw [this]) hab

include X O in
/-- **A created run with an auxiliary end has exactly one start.** -/
theorem Record.EmbedNew.newStarts (S : AddSrcEnds (Cat := Cat) (K := K) s (Cat.plusProgram s.program) J srcL)
    (x : WPos) (hx : Record.WLetter Cat K s' x) (hn : New x)
    (haux : (∃ f y, f < s'.faces.length ∧ Record.WAuxEnd Cat K s' f y ∧ Record.WLinked Cat K s' x (.content f y)) ∨
      (∃ κ k, Record.WSideAux Cat s' κ k ∧ Record.WLinked Cat K s' x (.side κ 2 k))) :
    ∃! a, ((∃ f y, a = .content f y ∧ f < s'.faces.length ∧ Record.WStart Cat K s' f y) ∨
      (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat s' κ k)) ∧ Record.WLinked Cat K s' x a := by
  have haux' : ∃ c, Record.AuxAt Cat K s' c ∧ Record.WLinked Cat K s' x c := by
    rcases haux with ⟨f, y, hf, ha, hl⟩ | ⟨κ, k, ha, hl⟩
    · exact ⟨_, .inl ⟨f, y, rfl, hf, ha⟩, hl⟩
    · exact ⟨_, .inr ⟨κ, k, rfl, ha⟩, hl⟩
  show ∃! a, Record.StartAt Cat K s' a ∧ Record.WLinked Cat K s' x a
  rcases H.new_cases hn with hout | ⟨y, rfl, hy, hny⟩
  · cases hlab : olab x with
    | inl k =>
      obtain ⟨hk, hl⟩ := O.attached x k hx hout hlab
      obtain ⟨hin, hnm, hrl⟩ := X.attached_jNew_add (oJ := oJ) hk
      have hiff := linked_iff_of_linked_add hl
      obtain ⟨c, hc, hlc⟩ := haux'
      obtain ⟨a, ⟨ha, hla⟩, hua⟩ := H.jNew_start X O S hin hnm hrl ⟨c, hc, (hiff c).mp hlc⟩
      exact ⟨a, ⟨ha, (hiff a).mpr hla⟩, fun a' ⟨ha', hla'⟩ => hua a' ⟨ha', (hiff a').mp hla'⟩⟩
    | inr j =>
      obtain ⟨-, -, -, hl1, hl2⟩ := O.inner x j hx hout hlab
      have hu : ∀ c, Record.WEnd Cat K s' c → Record.WLinked Cat K s' x c → c = iEnd₁ j ∨ c = iEnd₂ j := by
        intro c hc hlc
        have hcn := H.newClosed hlc hn
        have hcls := (H.cls_linked O hlc hn).symm
        rw [addCls_out hout, hlab] at hcls
        rcases H.new_cases hcn with hco | ⟨z, rfl, hz, -⟩
        · rw [addCls_out hco] at hcls
          cases hl' : olab c with
          | inl k => rw [hl'] at hcls; cases hcls
          | inr j' =>
            rw [hl'] at hcls
            cases hcls
            exact O.innerEnds c j hc hco hl'
        · rw [addCls_in hz] at hcls; cases hcls
      exact existsUnique_start_of_two_add hl1 hl2 hu (O.innerStart x j hx hout hlab) haux'
  · exact H.jNew_start X O S hy hny (H.embed.letter y (H.runLetter hx) hy) haux'

end Arcs

end SymPlGH.Paper.Section14Record
