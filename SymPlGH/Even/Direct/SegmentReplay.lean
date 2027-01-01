module

public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.SegmentWords

/-!
# The segments of the ribbons, replayed along the wiring record

Lemma 14.23 (the storage of the strings and the wiring record): at a join the two
lists of segments are concatenated, at a turn reversed and dualized, and at a passage decorated by its slot action, so
that forward replay of a recorded operation preserves the origin and transported position of every surviving old
letter.

The events of the wiring record act on the lists of segments of the ribbons as they act on the letters
(`applySegEvent`, `replaySegs`): a cut, a join and a subdivision cut out intervals of the lists and write them, a turn
writes the reversed dual of an interval, a continuation writes an interval with its ranks raised.

* `applyEventG`, `replayG`: the events on words of any kind, a turn applying `dualA` and a continuation `passA` to the
  entries; `applyEventG_map`, `replayG_map`: they commute with a map of the entries; `applyEvent_eq_applyEventG`,
  `replayRecord_eq_replayG`: the replay of labelled letters is the case `dualLabelled`, `id`.
* `SegRep.applySegEvent_spec`, `SegRep.replaySegs_spec`: the events on the segments represent the events on their
  words.
* `segsFlattenR_applySegEvent`, `segsUniformR_applySegEvent`, `segsRanksR_applySegEvent`, `fits_applySegEvent` and
  their replays along a record.
* `applyEventG_letters`, `replayG_letters`: the replay of the letters is the replay of the labelled letters, read on the
  letters; `MacroState.ReplaysOld.segsWord`: the replayed segments spell every ribbon of old letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The segments of an interval of a ribbon. -/
def sliceSegsOf (S : ℕ → List RSeg) (iv : WiringInterval) : List RSeg := sliceSegs (S iv.1) iv.2.1 iv.2.2

/-- Write segments over an interval of a ribbon. -/
def writeSegs (S : ℕ → List RSeg) (iv : WiringInterval) (piece : List RSeg) : ℕ → List RSeg :=
  Function.update S iv.1 (takeSegs iv.2.1 (S iv.1) ++ piece ++ dropSegs (iv.2.1 + iv.2.2) (S iv.1))

/-- Write consecutive pieces of a list of segments over the listed intervals. -/
def writePiecesSegs (S : ℕ → List RSeg) : List RSeg → List WiringInterval → ℕ → List RSeg
  | _, [] => S
  | l, o :: outs => writePiecesSegs (writeSegs S o (takeSegs o.2.2 l)) (dropSegs o.2.2 l) outs

/-- **One event of the wiring record on the segments of the ribbons** (as `applyEvent` on their letters). -/
def applySegEvent (S : ℕ → List RSeg) (ev : WiringEvent) : ℕ → List RSeg :=
  if ev.1 = WiringEvent.cut then
    match ev.2 with
    | [a, b, c] => writeSegs (writeSegs S b (takeSegs b.2.2 (sliceSegsOf S a))) c (dropSegs b.2.2 (sliceSegsOf S a))
    | _ => S
  else if ev.1 = WiringEvent.join then
    match ev.2 with
    | [a, b, c] => writeSegs S c (sliceSegsOf S a ++ sliceSegsOf S b)
    | _ => S
  else if ev.1 = WiringEvent.turn then
    match ev.2 with
    | [a, b] => writeSegs S b (dualSegsR (sliceSegsOf S a))
    | _ => S
  else if ev.1 = WiringEvent.subdivide then
    match ev.2 with
    | a :: outs => writePiecesSegs S (sliceSegsOf S a) outs
    | _ => S
  else if ev.1 = WiringEvent.continuation then
    match ev.2 with
    | [a, b] => writeSegs S b ((sliceSegsOf S a).map RSeg.rankUp)
    | _ => S
  else S

/-- **The segments replayed along a record.** -/
def replaySegs (S : ℕ → List RSeg) (record : List WiringEvent) : ℕ → List RSeg :=
  record.foldl applySegEvent S

/-! ## The events on words of any kind -/

section Generic

variable {α β : Type}

/-- The interval of a ribbon. -/
def sliceOfG (L : ℕ → List α) (iv : WiringInterval) : List α := ((L iv.1).drop iv.2.1).take iv.2.2

/-- Write a piece over an interval of a ribbon. -/
def writeIntoG (L : ℕ → List α) (iv : WiringInterval) (piece : List α) : ℕ → List α :=
  Function.update L iv.1 ((L iv.1).take iv.2.1 ++ piece ++ (L iv.1).drop (iv.2.1 + iv.2.2))

/-- Write consecutive pieces of a word over the listed intervals. -/
def writePiecesG (L : ℕ → List α) : List α → List WiringInterval → ℕ → List α
  | _, [] => L
  | w, o :: outs => writePiecesG (writeIntoG L o (w.take o.2.2)) (w.drop o.2.2) outs

/-- **One event of the wiring record on words of any kind** (`applyEvent` for labelled letters): a turn reverses the
interval and applies `dualA` to its entries, a continuation applies `passA`. -/
def applyEventG (dualA passA : α → α) (L : ℕ → List α) (ev : WiringEvent) : ℕ → List α :=
  if ev.1 = WiringEvent.cut then
    match ev.2 with
    | [a, b, c] => writeIntoG (writeIntoG L b ((sliceOfG L a).take b.2.2)) c ((sliceOfG L a).drop b.2.2)
    | _ => L
  else if ev.1 = WiringEvent.join then
    match ev.2 with
    | [a, b, c] => writeIntoG L c (sliceOfG L a ++ sliceOfG L b)
    | _ => L
  else if ev.1 = WiringEvent.turn then
    match ev.2 with
    | [a, b] => writeIntoG L b ((sliceOfG L a).reverse.map dualA)
    | _ => L
  else if ev.1 = WiringEvent.subdivide then
    match ev.2 with
    | a :: outs => writePiecesG L (sliceOfG L a) outs
    | _ => L
  else if ev.1 = WiringEvent.continuation then
    match ev.2 with
    | [a, b] => writeIntoG L b ((sliceOfG L a).map passA)
    | _ => L
  else L

/-- The events on words along a record. -/
def replayG (dualA passA : α → α) (L : ℕ → List α) (record : List WiringEvent) : ℕ → List α :=
  record.foldl (applyEventG dualA passA) L

/-- Slicing mapped words is mapping the slice. -/
theorem sliceOfG_map (f : α → β) (L : ℕ → List α) (iv : WiringInterval) :
    sliceOfG (fun e => (L e).map f) iv = (sliceOfG L iv).map f := by
  simp only [sliceOfG, List.map_take, List.map_drop]

/-- Writing into mapped words is mapping the write. -/
theorem writeIntoG_map (f : α → β) (L : ℕ → List α) (iv : WiringInterval) (piece : List α) :
    writeIntoG (fun e => (L e).map f) iv (piece.map f) = fun e => (writeIntoG L iv piece e).map f := by
  funext e
  by_cases he : e = iv.1
  · subst he
    simp only [writeIntoG, Function.update_self, List.map_append, List.map_take, List.map_drop]
  · simp only [writeIntoG, Function.update_of_ne he]

/-- Writing pieces into mapped words is mapping the write. -/
theorem writePiecesG_map (f : α → β) : ∀ (L : ℕ → List α) (w : List α) (outs : List WiringInterval),
    writePiecesG (fun e => (L e).map f) (w.map f) outs = fun e => (writePiecesG L w outs e).map f
  | _, _, [] => rfl
  | L, w, o :: outs => by
      simp only [writePiecesG]
      rw [← List.map_take, ← List.map_drop, writeIntoG_map, writePiecesG_map]

/-- **The events commute with a map of the entries** that carries the dual and the passage of one kind to those of the
other. -/
theorem applyEventG_map (f : α → β) {dualA passA : α → α} {dualB passB : β → β}
    (hd : ∀ x, f (dualA x) = dualB (f x)) (hp : ∀ x, f (passA x) = passB (f x)) (L : ℕ → List α)
    (ev : WiringEvent) :
    applyEventG dualB passB (fun e => (L e).map f) ev = fun e => (applyEventG dualA passA L ev e).map f := by
  have hdA : f ∘ dualA = dualB ∘ f := funext hd
  have hpA : f ∘ passA = passB ∘ f := funext hp
  have hturn : ∀ l : List α, (l.map f).reverse.map dualB = (l.reverse.map dualA).map f := fun l => by
    simp only [List.map_reverse, List.map_map, hdA]
  have hpass : ∀ l : List α, (l.map f).map passB = (l.map passA).map f := fun l => by
    simp only [List.map_map, hpA]
  obtain ⟨k, l⟩ := ev
  unfold applyEventG
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try rfl
    dsimp only
    rw [sliceOfG_map, ← List.map_take, ← List.map_drop, writeIntoG_map, writeIntoG_map]
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try rfl
    dsimp only
    rw [sliceOfG_map, sliceOfG_map, ← List.map_append, writeIntoG_map]
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try rfl
    dsimp only
    rw [sliceOfG_map, hturn, writeIntoG_map]
  · rcases l with _ | ⟨a, outs⟩
    · rfl
    · dsimp only
      rw [sliceOfG_map, writePiecesG_map]
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try rfl
    dsimp only
    rw [sliceOfG_map, hpass, writeIntoG_map]
  · rfl

/-- Replaying mapped words is mapping the replay, when the map respects the operations. -/
theorem replayG_map (f : α → β) {dualA passA : α → α} {dualB passB : β → β}
    (hd : ∀ x, f (dualA x) = dualB (f x)) (hp : ∀ x, f (passA x) = passB (f x)) :
    ∀ (L : ℕ → List α) (record : List WiringEvent),
      replayG dualB passB (fun e => (L e).map f) record = fun e => (replayG dualA passA L record e).map f
  | _, [] => rfl
  | L, ev :: rest => by
      change replayG dualB passB (applyEventG dualB passB (fun e => (L e).map f) ev) rest =
        fun e => (replayG dualA passA (applyEventG dualA passA L ev) rest e).map f
      rw [applyEventG_map f hd hp, replayG_map f hd hp]

end Generic

/-- Writing pieces is the generic write of pieces. -/
theorem writePieces_eq_writePiecesG : ∀ (L : ℕ → LabelledWord) (w : LabelledWord) (outs : List WiringInterval),
    writePieces L w outs = writePiecesG L w outs
  | _, _, [] => rfl
  | L, w, o :: outs => writePieces_eq_writePiecesG (writeInto L o (w.take o.2.2)) (w.drop o.2.2) outs

/-- **The replay of labelled letters is the event replay with `dualLabelled` at a turn.** -/
theorem applyEvent_eq_applyEventG (L : ℕ → LabelledWord) (ev : WiringEvent) :
    applyEvent L ev = applyEventG dualLabelled id L ev := by
  obtain ⟨k, l⟩ := ev
  unfold applyEvent applyEventG
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> rfl
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> rfl
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl
  · rcases l with _ | ⟨a, outs⟩
    · rfl
    · exact writePieces_eq_writePiecesG L _ outs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try rfl
    show writeInto L b (sliceOf L a) = writeIntoG L b ((sliceOfG L a).map id)
    rw [List.map_id]
    rfl
  · rfl

/-- Replaying the record is the generic replay. -/
theorem replayRecord_eq_replayG (L : ℕ → LabelledWord) (record : List WiringEvent) :
    replayRecord L record = replayG dualLabelled id L record := by
  have h : applyEvent = applyEventG dualLabelled id :=
    funext fun L => funext fun ev => applyEvent_eq_applyEventG L ev
  unfold replayRecord replayG
  rw [h]

/-- The letters of the generic replay are the letters of the replay. -/
theorem replayG_letters (L : ℕ → LabelledWord) (record : List WiringEvent) (e : ℕ) :
    replayG Letter.dual id (fun e => (L e).map Prod.fst) record e = (replayRecord L record e).map Prod.fst := by
  rw [replayRecord_eq_replayG, replayG_map Prod.fst (dualA := dualLabelled) (passA := id)
    (dualB := Letter.dual) (passB := id) (fun _ => rfl) (fun _ => rfl)]

/-! ## The events on segments represent the events on their words -/

namespace SegRep

variable {α : Type} (Rp : SegRep α)

/-- The segments of every ribbon are good. -/
def AllGoodS (S : ℕ → List RSeg) : Prop := ∀ e, Rp.AllGood (S e)

/-- Slicing segments represents the slice and keeps them good. -/
theorem sliceSegsOf_spec (S : ℕ → List RSeg) (hg : Rp.AllGoodS S) (iv : WiringInterval) :
    Rp.segs (sliceSegsOf S iv) = sliceOfG (fun e => Rp.segs (S e)) iv ∧ Rp.AllGood (sliceSegsOf S iv) :=
  Rp.sliceSegs_spec (S iv.1) (hg iv.1) iv.2.1 iv.2.2

/-- Writing segments represents the write. -/
theorem writeSegs_spec (S : ℕ → List RSeg) (hg : Rp.AllGoodS S) (iv : WiringInterval) (piece : List RSeg)
    (hp : Rp.AllGood piece) :
    (fun e => Rp.segs (writeSegs S iv piece e)) = writeIntoG (fun e => Rp.segs (S e)) iv (Rp.segs piece) ∧
      Rp.AllGoodS (writeSegs S iv piece) := by
  obtain ⟨et, gt⟩ := Rp.takeSegs_spec iv.2.1 (S iv.1) (hg iv.1)
  obtain ⟨ed, gd⟩ := Rp.dropSegs_spec (iv.2.1 + iv.2.2) (S iv.1) (hg iv.1)
  refine ⟨funext fun e => ?_, fun e => ?_⟩
  · by_cases he : e = iv.1
    · subst he
      simp only [writeSegs, writeIntoG, Function.update_self]
      rw [segs_append, segs_append, et, ed]
    · simp only [writeSegs, writeIntoG, Function.update_of_ne he]
  · by_cases he : e = iv.1
    · subst he
      simp only [writeSegs, Function.update_self]
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact gt t ht
        · exact hp t ht
      · exact gd t ht
    · simp only [writeSegs, Function.update_of_ne he]
      exact hg e

/-- Writing segment pieces represents the write of pieces. -/
theorem writePiecesSegs_spec : ∀ (outs : List WiringInterval) (S : ℕ → List RSeg) (l : List RSeg),
    Rp.AllGoodS S → Rp.AllGood l →
    (fun e => Rp.segs (writePiecesSegs S l outs e)) = writePiecesG (fun e => Rp.segs (S e)) (Rp.segs l) outs ∧
      Rp.AllGoodS (writePiecesSegs S l outs)
  | [], _, _, hg, _ => ⟨rfl, hg⟩
  | o :: outs, S, l, hg, hl => by
      obtain ⟨et, gt⟩ := Rp.takeSegs_spec o.2.2 l hl
      obtain ⟨ed, gd⟩ := Rp.dropSegs_spec o.2.2 l hl
      obtain ⟨ew, gw⟩ := Rp.writeSegs_spec S hg o _ gt
      obtain ⟨e, g⟩ := writePiecesSegs_spec outs _ _ gw gd
      refine ⟨?_, g⟩
      simp only [writePiecesSegs, writePiecesG]
      rw [e, ew, et, ed]

/-- **The events on the segments represent the events on their words**: when all segments are good, the words of the
segments after an event are the words after the event, and the segments stay good. -/
theorem applySegEvent_spec (S : ℕ → List RSeg) (hg : Rp.AllGoodS S) (ev : WiringEvent) :
    (fun e => Rp.segs (applySegEvent S ev e)) =
        applyEventG Rp.dualA Rp.passA (fun e => Rp.segs (S e)) ev ∧ Rp.AllGoodS (applySegEvent S ev) := by
  obtain ⟨k, l⟩ := ev
  unfold applySegEvent applyEventG
  split_ifs
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact ⟨rfl, hg⟩
    obtain ⟨es, gs⟩ := Rp.sliceSegsOf_spec S hg a
    obtain ⟨et, gt⟩ := Rp.takeSegs_spec b.2.2 _ gs
    obtain ⟨ed, gd⟩ := Rp.dropSegs_spec b.2.2 _ gs
    obtain ⟨e1, g1⟩ := Rp.writeSegs_spec S hg b _ gt
    obtain ⟨e2, g2⟩ := Rp.writeSegs_spec _ g1 c _ gd
    exact ⟨by rw [e2, e1, ed, et, es], g2⟩
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals try exact ⟨rfl, hg⟩
    obtain ⟨ea, ga⟩ := Rp.sliceSegsOf_spec S hg a
    obtain ⟨eb, gb⟩ := Rp.sliceSegsOf_spec S hg b
    have gab : Rp.AllGood (sliceSegsOf S a ++ sliceSegsOf S b) := fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · exact ga t ht
      · exact gb t ht
    obtain ⟨e1, g1⟩ := Rp.writeSegs_spec S hg c _ gab
    exact ⟨by rw [e1, segs_append, ea, eb], g1⟩
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact ⟨rfl, hg⟩
    obtain ⟨ea, ga⟩ := Rp.sliceSegsOf_spec S hg a
    obtain ⟨ed, gd⟩ := Rp.dualSegs_spec _ ga
    obtain ⟨e1, g1⟩ := Rp.writeSegs_spec S hg b _ gd
    exact ⟨by rw [e1, ed, ea], g1⟩
  · rcases l with _ | ⟨a, outs⟩
    · exact ⟨rfl, hg⟩
    · obtain ⟨ea, ga⟩ := Rp.sliceSegsOf_spec S hg a
      obtain ⟨e1, g1⟩ := Rp.writePiecesSegs_spec outs S _ hg ga
      exact ⟨by rw [e1, ea], g1⟩
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals try exact ⟨rfl, hg⟩
    obtain ⟨ea, ga⟩ := Rp.sliceSegsOf_spec S hg a
    obtain ⟨er, gr⟩ := Rp.rankUp_spec _ ga
    obtain ⟨e1, g1⟩ := Rp.writeSegs_spec S hg b _ gr
    exact ⟨by rw [e1, er, ea], g1⟩
  · exact ⟨rfl, hg⟩

/-- **The replay of the segments represents the replay of their words.** -/
theorem replaySegs_spec : ∀ (record : List WiringEvent) (S : ℕ → List RSeg), Rp.AllGoodS S →
    (fun e => Rp.segs (replaySegs S record e)) =
        replayG Rp.dualA Rp.passA (fun e => Rp.segs (S e)) record ∧ Rp.AllGoodS (replaySegs S record)
  | [], _, hg => ⟨rfl, hg⟩
  | ev :: rest, S, hg => by
      obtain ⟨e1, g1⟩ := Rp.applySegEvent_spec S hg ev
      obtain ⟨e2, g2⟩ := replaySegs_spec rest _ g1
      refine ⟨?_, g2⟩
      change (fun e => Rp.segs (replaySegs (applySegEvent S ev) rest e)) =
        replayG Rp.dualA Rp.passA (applyEventG Rp.dualA Rp.passA (fun e => Rp.segs (S e)) ev) rest
      rw [e2, e1]

end SegRep

/-! ## The letters, the directions and the ranks after the events -/

/-- Replaying segments keeps them flattening to the replayed words. -/
theorem segsFlattenR_replaySegs {ws : WordProgram} {S : ℕ → List RSeg} {W : ℕ → Word} (hW : SegsFlattenR ws S W)
    (fits : ∀ e, ∀ s ∈ S e, s.Fits ws) (record : List WiringEvent) :
    SegsFlattenR ws (replaySegs S record) (replayG Letter.dual id W record) := by
  intro e
  have e1 := congrFun ((wordRep ws).replaySegs_spec record S fits).1 e
  have hW' : (fun e => (wordRep ws).segs (S e)) = W := funext hW
  rw [hW'] at e1
  exact e1

/-! ## The segments of a state -/

/-- **The replayed segments spell every ribbon of old letters**: if the labelled replay of the record of a state
reproduces its ribbons of old letters, the segments replayed along the record from segments that fit the program and
spell the start reproduce them too. -/
theorem MacroState.ReplaysOld.segsWord {oldLetters : List ℕ} {m : MacroState} {L₀ : ℕ → LabelledWord}
    {ws : WordProgram} {S₀ : ℕ → List RSeg} (h : m.ReplaysOld oldLetters (replayRecord L₀ m.wiring))
    (seed : SegsFlattenR ws S₀ fun e => (L₀ e).map Prod.fst) (fits : ∀ e, ∀ s ∈ S₀ e, s.Fits ws) :
    ∀ e ∈ m.1.2.1.map Prod.fst, (∀ a ∈ macroWord m.1 e, a.1 ∈ oldLetters) →
      segsWord ws (replaySegs S₀ m.wiring e) = macroWord m.1 e := by
  intro e he old
  rw [segsFlattenR_replaySegs seed fits m.wiring e, replayG_letters]
  exact h e he old

end SymPlGH.Record.Direct
