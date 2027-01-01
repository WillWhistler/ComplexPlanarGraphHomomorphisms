module

public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.FreshBase

/-!
# The labels of a replay and the strand starts

Lemma 14.23 (a strand ends at a leg of a bounded coupon that is not a
continuation, such as a vacuum or a current cup, and every constructor adds boundedly many such ends), Lemma 14.34
(every strand of the expansion has a chosen start with a variable, and a letter at the
entrance carries its start variable).

The replay of a wiring record moves labelled letters only: a property of the labels of the initial words holds for the
labels of the replayed words (`LabelsSat.replayRecord`; every label of the replay is a label of the initial words,
`replayRecord_labels`), and the labels of a replay depend only on the labels of the initial words
(`SameLabels.replayRecord`). The replay of a continuation of an interval onto itself changes nothing
(`applyEvent_selfContinuation`, `replayRecord_selfContinuations`).

The strand starts of a state, written as labelled words with one letter per start on its ribbon (`startsLabelled`),
are the positions of the words `W` from which its record replays when they carry the same labels
(`MacroState.StartsOf`): the starts of the entrance and those of the wires born later, each the start of a new strand.
Then every label of the replay is a start (`MacroState.StartsOf.labels_mem`). `MacroState.StartsHistory`: the replay
from such words reproduces every ribbon word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The labels of a replay -/

/-- Every label of the words of the labelling `L` satisfies `P`. -/
def LabelsSat (P : ℕ × ℕ → Prop) (L : ℕ → LabelledWord) : Prop := ∀ e, ∀ t ∈ L e, P t.2

/-- The labels of the words of a labelling. -/
def LabelsIn (L : ℕ → LabelledWord) (lab : ℕ × ℕ) : Prop := ∃ e, ∃ t ∈ L e, t.2 = lab

section Labels

variable {P : ℕ × ℕ → Prop} {L : ℕ → LabelledWord}

/-- A slice of labels satisfying `P` satisfies `P`. -/
theorem LabelsSat.sliceOf (h : LabelsSat P L) (iv : WiringInterval) : ∀ t ∈ SymPlGH.Record.Direct.sliceOf L iv, P t.2 :=
  fun t ht => h iv.1 t (List.mem_of_mem_drop (List.mem_of_mem_take ht))

/-- Writing a piece satisfying `P` into labels satisfying `P` gives labels satisfying `P`. -/
theorem LabelsSat.writeInto (h : LabelsSat P L) (iv : WiringInterval) {piece : LabelledWord}
    (hp : ∀ t ∈ piece, P t.2) : LabelsSat P (SymPlGH.Record.Direct.writeInto L iv piece) := by
  intro e t ht
  unfold SymPlGH.Record.Direct.writeInto at ht
  by_cases he : e = iv.1
  · subst he
    rw [Function.update_self] at ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact h _ t (List.mem_of_mem_take ht)
      · exact hp t ht
    · exact h _ t (List.mem_of_mem_drop ht)
  · rw [Function.update_of_ne he] at ht
    exact h e t ht

/-- Writing pieces satisfying `P` into labels satisfying `P` gives labels satisfying `P`. -/
theorem LabelsSat.writePieces : ∀ (L : ℕ → LabelledWord) (w : LabelledWord) (outs : List WiringInterval),
    LabelsSat P L → (∀ t ∈ w, P t.2) → LabelsSat P (SymPlGH.Record.Direct.writePieces L w outs)
  | _, _, [], h, _ => h
  | L, w, o :: outs, h, hw =>
      LabelsSat.writePieces (SymPlGH.Record.Direct.writeInto L o (w.take o.2.2)) (w.drop o.2.2) outs
        (h.writeInto o fun t ht => hw t (List.mem_of_mem_take ht)) fun t ht => hw t (List.mem_of_mem_drop ht)

/-- **One replayed event moves labelled letters only.** -/
theorem LabelsSat.applyEvent (h : LabelsSat P L) (ev : WiringEvent) :
    LabelsSat P (SymPlGH.Record.Direct.applyEvent L ev) := by
  obtain ⟨k,l⟩ := ev
  unfold SymPlGH.Record.Direct.applyEvent
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact (h.writeInto b fun t ht => h.sliceOf a t (List.mem_of_mem_take ht)).writeInto c
      fun t ht => h.sliceOf a t (List.mem_of_mem_drop ht)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact h.writeInto c fun t ht => (List.mem_append.mp ht).elim (h.sliceOf a t) (h.sliceOf b t)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact h
    dsimp only
    refine h.writeInto b fun t ht => ?_
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
    exact h.sliceOf a t' (List.mem_reverse.mp ht')
  · rcases l with _ | ⟨a, outs⟩
    all_goals try exact h
    dsimp only
    exact LabelsSat.writePieces _ _ outs h (h.sliceOf a)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact h.writeInto b (h.sliceOf a)
  · exact h

/-- **The replay of a record moves labelled letters only** (Lemma 14.34): a property of the labels
of the initial words holds for the labels of the replayed words. -/
theorem LabelsSat.replayRecord (h : LabelsSat P L) :
    ∀ record : List WiringEvent, LabelsSat P (SymPlGH.Record.Direct.replayRecord L record) := by
  intro record
  induction record using List.reverseRecOn with
  | nil => exact h
  | append_singleton rec ev ih =>
      rw [replayRecord_append]
      exact ih.applyEvent ev

end Labels

/-- **Every label of the replay is a label of the initial words** (Lemma 14.34). -/
theorem replayRecord_labels (init : ℕ → LabelledWord) (record : List WiringEvent) :
    LabelsSat (LabelsIn init) (replayRecord init record) :=
  LabelsSat.replayRecord (fun e t ht => ⟨e,t,ht,rfl⟩) record

/-! ## The labels of a replay depend only on the initial labels -/

/-- Two labellings carry the same labels at every ribbon. -/
def SameLabels (L L' : ℕ → LabelledWord) : Prop := ∀ e, (L e).map Prod.snd = (L' e).map Prod.snd

section SameLabels

variable {L L' : ℕ → LabelledWord}

/-- Slices of words with the same labels have the same labels. -/
theorem SameLabels.sliceOf (h : SameLabels L L') (iv : WiringInterval) :
    (SymPlGH.Record.Direct.sliceOf L iv).map Prod.snd = (SymPlGH.Record.Direct.sliceOf L' iv).map Prod.snd := by
  unfold SymPlGH.Record.Direct.sliceOf
  rw [List.map_take, List.map_drop, List.map_take, List.map_drop, h iv.1]

/-- Writing pieces with the same labels into words with the same labels gives words with the same
labels. -/
theorem SameLabels.writeInto (h : SameLabels L L') (iv : WiringInterval) {piece piece' : LabelledWord}
    (hp : piece.map Prod.snd = piece'.map Prod.snd) :
    SameLabels (SymPlGH.Record.Direct.writeInto L iv piece) (SymPlGH.Record.Direct.writeInto L' iv piece') := by
  intro e
  unfold SymPlGH.Record.Direct.writeInto
  by_cases he : e = iv.1
  · subst he
    rw [Function.update_self, Function.update_self]
    simp only [List.map_append, List.map_take, List.map_drop, h iv.1, hp]
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact h e

/-- Writing pieces with the same labels into words with the same labels gives words with the same
labels. -/
theorem SameLabels.writePieces : ∀ (L L' : ℕ → LabelledWord) (w w' : LabelledWord) (outs : List WiringInterval),
    SameLabels L L' → w.map Prod.snd = w'.map Prod.snd →
      SameLabels (SymPlGH.Record.Direct.writePieces L w outs) (SymPlGH.Record.Direct.writePieces L' w' outs)
  | _, _, _, _, [], h, _ => h
  | L, L', w, w', o :: outs, h, hw =>
      SameLabels.writePieces (SymPlGH.Record.Direct.writeInto L o (w.take o.2.2))
        (SymPlGH.Record.Direct.writeInto L' o (w'.take o.2.2)) (w.drop o.2.2) (w'.drop o.2.2) outs
        (h.writeInto o (by rw [List.map_take, List.map_take, hw])) (by rw [List.map_drop, List.map_drop, hw])

/-- **One replayed event keeps the agreement of the labels.** -/
theorem SameLabels.applyEvent (h : SameLabels L L') (ev : WiringEvent) :
    SameLabels (SymPlGH.Record.Direct.applyEvent L ev) (SymPlGH.Record.Direct.applyEvent L' ev) := by
  obtain ⟨k,l⟩ := ev
  unfold SymPlGH.Record.Direct.applyEvent
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact (h.writeInto b (by rw [List.map_take, List.map_take, h.sliceOf a])).writeInto c
      (by rw [List.map_drop, List.map_drop, h.sliceOf a])
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact h.writeInto c (by rw [List.map_append, List.map_append, h.sliceOf a, h.sliceOf b])
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact h
    dsimp only
    refine h.writeInto b ?_
    rw [List.map_map, List.map_map, List.map_reverse, List.map_reverse]
    exact congrArg List.reverse (h.sliceOf a)
  · rcases l with _ | ⟨a, outs⟩
    all_goals try exact h
    dsimp only
    exact SameLabels.writePieces _ _ _ _ outs h (h.sliceOf a)
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact h
    dsimp only
    exact h.writeInto b (h.sliceOf a)
  · exact h

/-- **The labels of a replay depend only on the initial labels.** -/
theorem SameLabels.replayRecord (h : SameLabels L L') :
    ∀ record : List WiringEvent,
      SameLabels (SymPlGH.Record.Direct.replayRecord L record) (SymPlGH.Record.Direct.replayRecord L' record) := by
  intro record
  induction record using List.reverseRecOn with
  | nil => exact h
  | append_singleton rec ev ih =>
      rw [replayRecord_append, replayRecord_append]
      exact ih.applyEvent ev

end SameLabels

/-! ## Continuations of an interval onto itself -/

/-- **The replay of a continuation of an interval onto itself changes nothing** (Lemma 14.23: the entrance and a
born wire
are listed by such a continuation). -/
theorem applyEvent_selfContinuation (L : ℕ → LabelledWord) (iv : WiringInterval) :
    applyEvent L (WiringEvent.continuation,[iv,iv]) = L := by
  have h1 : WiringEvent.continuation ≠ WiringEvent.cut := by decide
  have h2 : WiringEvent.continuation ≠ WiringEvent.join := by decide
  have h3 : WiringEvent.continuation ≠ WiringEvent.turn := by decide
  have h4 : WiringEvent.continuation ≠ WiringEvent.subdivide := by decide
  unfold applyEvent
  simp only [h1, h2, h3, h4, ↓reduceIte]
  funext e
  unfold writeInto sliceOf
  by_cases he : e = iv.1
  · subst he
    rw [Function.update_self, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rw [Function.update_of_ne he]

/-- **Appending continuations of intervals onto themselves keeps the replay.** -/
theorem replayRecord_selfContinuations (L : ℕ → LabelledWord) :
    ∀ (ivs : List WiringInterval) (record : List WiringEvent),
      replayRecord L (record ++ ivs.map fun iv => (WiringEvent.continuation,[iv,iv])) = replayRecord L record
  | [], record => by simp
  | iv :: ivs, record => by
      have e : record ++ (iv :: ivs).map (fun iv => (WiringEvent.continuation,[iv,iv])) =
          (record ++ [(WiringEvent.continuation,[iv,iv])]) ++ ivs.map fun iv => (WiringEvent.continuation,[iv,iv]) := by
        simp
      rw [e, replayRecord_selfContinuations L ivs, replayRecord_append]
      exact applyEvent_selfContinuation _ iv

/-! ## The strand starts -/

/-- **The strand starts as labelled words**: at every ribbon, one letter per start on it, in the order of the starts,
labelled by the start. -/
def startsLabelled (sts : List StrandStart) : ℕ → LabelledWord :=
  fun e => (sts.filter fun s => s.1 = e).map fun s => (((0 : ℕ),false),s)

/-- The ribbons of a list of starts, each once. -/
def startRibbons (sts : List StrandStart) : List ℕ := (sts.map Prod.fst).dedup

/-- A ribbon without starts has no labelled starts. -/
theorem startsLabelled_off {sts : List StrandStart} {e : ℕ} (h : e ∉ startRibbons sts) : startsLabelled sts e = [] := by
  unfold startsLabelled
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro s hs hse
  exact h (List.mem_dedup.mpr (List.mem_map.mpr ⟨s,hs,of_decide_eq_true hse⟩))

/-- **The starts of a state are the positions of the words `W`** (Lemmas 14.23 and 14.34): on every ribbon the starts
are the positions of its word in `W`, in order (the starts of the entrance and of the wires born later). -/
def MacroState.StartsOf (m : MacroState) (W : ℕ → Word) : Prop :=
  ∀ e, (startsLabelled m.strands e).map Prod.snd = (entranceLabel W e).map Prod.snd

/-- **The replay from the words of the starts reproduces every ribbon word** (for Lemma 14.34). -/
def MacroState.StartsHistory (m : MacroState) : Prop :=
  ∃ W : ℕ → Word, m.StartsOf W ∧
    ∀ e ∈ m.1.2.1.map Prod.fst, (replayRecord (entranceLabel W) m.wiring e).map Prod.fst = macroWord m.1 e

/-- The labelled word of a ribbon depends only on its word. -/
theorem entranceLabel_eq_of {W₁ W₂ : ℕ → Word} {e : ℕ} (h : W₁ e = W₂ e) : entranceLabel W₁ e = entranceLabel W₂ e := by
  unfold entranceLabel
  rw [h]

/-- The starts depend only on the list of starts. -/
theorem MacroState.StartsOf.of_strands {m m' : MacroState} {W : ℕ → Word} (h : m.StartsOf W)
    (e : m'.strands = m.strands) : m'.StartsOf W := by
  intro x
  rw [e]
  exact h x

/-- **The words of the starts may be emptied above every start** (the names above the base of a state carry no
start). -/
theorem MacroState.StartsOf.fresh {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) {b : ℕ}
    (below : ∀ st ∈ m.strands, st.1 < b) : m.StartsOf fun e => if b ≤ e then [] else W e := by
  intro e
  by_cases he : b ≤ e
  · have l : startsLabelled m.strands e = [] := by
      unfold startsLabelled
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro s hs hse
      have := below s hs
      have := of_decide_eq_true hse
      omega
    rw [l]
    simp [entranceLabel, he]
  · rw [h e]
    exact congrArg (List.map Prod.snd) (entranceLabel_eq_of (by simp [he])).symm

/-- **The starts named by the record stay named** when the record grows and the starts stay. -/
theorem startsNamed_of_record {m m' : MacroState} (h : ∀ st ∈ m.strands, st.1 ∈ recordNames m.wiring)
    (es : m'.strands = m.strands) (ew : ∀ e ∈ recordNames m.wiring, e ∈ recordNames m'.wiring) :
    ∀ st ∈ m'.strands, st.1 ∈ recordNames m'.wiring := by
  intro st hst
  rw [es] at hst
  exact ew _ (h st hst)

/-- The labelled words of the starts carry the labels of the words of the starts. -/
theorem MacroState.StartsOf.same_labels {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) :
    SameLabels (startsLabelled m.strands) (entranceLabel W) := h

/-- **Every label of the replay is a start** (Lemma 14.34): the labels of the replay from the words of the starts are
starts. -/
theorem MacroState.StartsOf.labels_mem {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) :
    LabelsSat (· ∈ m.strands) (replayRecord (entranceLabel W) m.wiring) := by
  refine LabelsSat.replayRecord (fun e t ht => ?_) m.wiring
  have hm : t.2 ∈ (entranceLabel W e).map Prod.snd := List.mem_map_of_mem ht
  rw [← h e] at hm
  obtain ⟨u,hu,hut⟩ := List.mem_map.mp hm
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  rw [← hut]
  exact (List.mem_filter.mp hs).1

end SymPlGH.Record.Direct
