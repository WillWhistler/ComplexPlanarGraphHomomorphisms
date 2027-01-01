module

public import SymPlGH.Even.Direct.State

/-!
# The wiring record reproduces the ribbon words

Lemmas 14.23 and 14.34 (the wiring record, one event per cut, join, turn,
subdivision and continuation) and Lemma 14.34 (the forward calculation).
Every letter of the entrance is labelled by its entrance ribbon and its position there. Replaying
the events of the wiring record from the entrance carries these labelled letters along: a cut cuts
an interval, a join concatenates two, a turn reverses an interval and takes the dual letters, a
subdivision cuts an interval into consecutive pieces and a continuation copies an interval. The
**history invariant** says that the replay reproduces the word of every ribbon of the drawing.
The record of Lemma 14.34 reads its positions from this replay: the decorated words of the pieces of the hierarchy
are among its nodes.

* `LabelledWord`: letters with their entrance labels.
* `sliceOf`, `writeInto`, `applyEvent`, `replayRecord`: the forward replay of the record.
* `entranceLabel`: the entrance words, each letter labelled by its ribbon and position.
* `MacroState.HistoryInvariant`: **the replay reproduces every ribbon word**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Letters with their entrance labels: the entrance ribbon and the position of the letter in
its entrance word. -/
abbrev LabelledWord := List (Letter × (ℕ × ℕ))

/-- The labelled letters of an interval of a ribbon. -/
def sliceOf (L : ℕ → LabelledWord) (iv : WiringInterval) : LabelledWord :=
  ((L iv.1).drop iv.2.1).take iv.2.2

/-- Write labelled letters over an interval of a ribbon (for a fresh ribbon the interval starts
at `0` and the word is empty). -/
def writeInto (L : ℕ → LabelledWord) (iv : WiringInterval) (piece : LabelledWord) : ℕ → LabelledWord :=
  Function.update L iv.1 ((L iv.1).take iv.2.1 ++ piece ++ (L iv.1).drop (iv.2.1 + iv.2.2))

/-- The dual of a labelled letter: the letter with the opposite orientation, the same label. -/
def dualLabelled (p : Letter × (ℕ × ℕ)) : Letter × (ℕ × ℕ) := ((p.1.1,!p.1.2),p.2)

/-- Write consecutive pieces of a labelled word over the listed intervals. -/
def writePieces (L : ℕ → LabelledWord) : LabelledWord → List WiringInterval → ℕ → LabelledWord
  | _, [] => L
  | w, o :: outs => writePieces (writeInto L o (w.take o.2.2)) (w.drop o.2.2) outs

/-- **One event of the wiring record, replayed** (Lemmas 14.23 and 14.34 conventions, Lemma 14.34). -/
def applyEvent (L : ℕ → LabelledWord) (ev : WiringEvent) : ℕ → LabelledWord :=
  if ev.1 = WiringEvent.cut then
    match ev.2 with
    | [a,b,c] => writeInto (writeInto L b ((sliceOf L a).take b.2.2)) c ((sliceOf L a).drop b.2.2)
    | _ => L
  else if ev.1 = WiringEvent.join then
    match ev.2 with
    | [a,b,c] => writeInto L c (sliceOf L a ++ sliceOf L b)
    | _ => L
  else if ev.1 = WiringEvent.turn then
    match ev.2 with
    | [a,b] => writeInto L b ((sliceOf L a).reverse.map dualLabelled)
    | _ => L
  else if ev.1 = WiringEvent.subdivide then
    match ev.2 with
    | a :: outs => writePieces L (sliceOf L a) outs
    | _ => L
  else if ev.1 = WiringEvent.continuation then
    match ev.2 with
    | [a,b] => writeInto L b (sliceOf L a)
    | _ => L
  else L

/-- The forward replay of a wiring record (Lemma 14.34). -/
def replayRecord (init : ℕ → LabelledWord) (record : List WiringEvent) : ℕ → LabelledWord :=
  record.foldl applyEvent init

/-- The entrance words with every letter labelled by its ribbon and its position. -/
def entranceLabel (W : ℕ → Word) : ℕ → LabelledWord :=
  fun e => (List.finRange (W e).length).map fun j => ((W e).get j,(e,j.val))

/-- Replaying a concatenated record replays the two parts in order. -/
theorem replayRecord_append (init : ℕ → LabelledWord) (record events : List WiringEvent) :
    replayRecord init (record ++ events) = replayRecord (replayRecord init record) events := by
  simp [replayRecord,List.foldl_append]

/-- The labelled words of a state carried by the replay: the invariant at a state is the
invariant at its labelled words. -/
def MacroState.ReplaysTo (m : MacroState) (L : ℕ → LabelledWord) : Prop :=
  ∀ e ∈ m.1.2.1.map Prod.fst, (L e).map Prod.fst = macroWord m.1 e

/-- The labelled words `L` reproduce every ribbon of old letters (Lemmas 14.23 and 14.34: the physical strands are
erased from the record, so a ribbon carrying a physical letter need not replay). -/
def MacroState.ReplaysOld (oldLetters : List ℕ) (m : MacroState) (L : ℕ → LabelledWord) : Prop :=
  ∀ e ∈ m.1.2.1.map Prod.fst, (∀ a ∈ macroWord m.1 e, a.1 ∈ oldLetters) → (L e).map Prod.fst = macroWord m.1 e

/-- A state replaying to `L` replays to `L` on the old letters. -/
theorem MacroState.ReplaysTo.replaysOld {m : MacroState} {L : ℕ → LabelledWord} (h : m.ReplaysTo L)
    (oldLetters : List ℕ) : m.ReplaysOld oldLetters L :=
  fun e he _ => h e he

/-- With every letter old, the replay reproduces every ribbon. -/
theorem MacroState.ReplaysOld.replays_to {oldLetters : List ℕ} {m : MacroState} {L : ℕ → LabelledWord}
    (h : m.ReplaysOld oldLetters L) (old : ∀ e ∈ m.1.2.1.map Prod.fst, ∀ a ∈ macroWord m.1 e, a.1 ∈ oldLetters) :
    m.ReplaysTo L :=
  fun e he => h e he (old e he)

end SymPlGH.Record.Direct
