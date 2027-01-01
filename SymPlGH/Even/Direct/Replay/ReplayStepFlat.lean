module

public import SymPlGH.Even.Direct.RecordReplayTables

/-!
# One step of the table replay by indices

See Lemma 14.34. The table replay of one event (`stepT`) read with the intervals of the event at fixed
indices and the shape of the event as a test on its kind and its number of intervals (`stepFlat`, `stepFlat_eq`): the
form in which the step runs as a program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- The cut of an interval `a` into `b` and `c` on a table state. -/
def cutT (ts : TableState) (a b c : WiringInterval) : TableState :=
  let sl := sliceD ts.toState a
  let ts₁ := writeT ts (pieceFrozen sl.1 sl.2 b.2.2 true) b
  writeT ts₁ (pieceFrozen ts₁.1 sl.2 b.2.2 false) c

/-- The join of `a` and `b` into `c` on a table state. -/
def joinT (ts : TableState) (a b c : WiringInterval) : TableState :=
  let sa := sliceD ts.toState a
  let sb := sliceD (sa.1,ts.toState.2) b
  writeT ts (DecoProgram.push sb.1 (.cat sa.2 sb.2)) c

/-- The turn of `a` onto `b` on a table state. -/
def turnT (ts : TableState) (a b : WiringInterval) : TableState :=
  let sa := sliceD ts.toState a
  writeT ts (DecoProgram.push sa.1 (.dual sa.2)) b

/-- One output of a subdivision: the next piece written over its interval, the rest frozen. -/
def piecesStep (st : TableState × ℕ) (o : WiringInterval) : TableState × ℕ :=
  let t := pieceFrozen st.1.1 st.2 o.2.2 true
  let ts₁ := writeT st.1 t o
  let rest := pieceFrozen ts₁.1 st.2 o.2.2 false
  ((rest.1,ts₁.2),rest.2)

/-- Writing pieces with tables is a fold of the piece step. -/
theorem writePiecesT_fold : ∀ (outs : List WiringInterval) (ts : TableState) (r : ℕ),
    writePiecesT ts r outs = (outs.foldl piecesStep (ts,r)).1
  | [], _, _ => rfl
  | o :: outs, ts, r => by
      rw [List.foldl_cons]
      exact writePiecesT_fold outs _ _

/-- The subdivision of `a` into the outputs on a table state. -/
def subT (ts : TableState) (a : WiringInterval) (outs : List WiringInterval) : TableState :=
  let sa := sliceD ts.toState a
  writePiecesT (sa.1,ts.2) sa.2 outs

/-- The continuation of `a` onto `b` on a table state. -/
def contT (ts : TableState) (a b : WiringInterval) : TableState := writeT ts (sliceD ts.toState a) b

/-- **One event on a table state, by indices.** -/
def stepFlat (ts : TableState) (ev : WiringEvent) : TableState :=
  let a := ev.2.getD 0 (0,0,0)
  let b := ev.2.getD 1 (0,0,0)
  let c := ev.2.getD 2 (0,0,0)
  if (decide (ev.1 = WiringEvent.cut) && decide (ev.2.length = 3)) then cutT ts a b c
  else if (decide (ev.1 = WiringEvent.join) && decide (ev.2.length = 3)) then joinT ts a b c
  else if (decide (ev.1 = WiringEvent.turn) && decide (ev.2.length = 2)) then turnT ts a b
  else if (decide (ev.1 = WiringEvent.subdivide) && decide (1 ≤ ev.2.length)) then subT ts a (ev.2.drop 1)
  else if (decide (ev.1 = WiringEvent.continuation) && decide (ev.2.length = 2)) then contT ts a b
  else ts

/-- The flat replay step is the table replay step. -/
theorem stepFlat_eq (ts : TableState) (ev : WiringEvent) : stepFlat ts ev = stepT ts ev := by
  obtain ⟨k,l⟩ := ev
  unfold stepFlat stepT
  simp only [WiringEvent.cut, WiringEvent.join, WiringEvent.turn, WiringEvent.subdivide, WiringEvent.continuation]
  by_cases hk : k < 5
  · interval_cases k <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
      simp [cutT, joinT, turnT, subT, contT]
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    have h4 : k ≠ 4 := by omega
    simp [h0, h1, h2, h3, h4]

end SymPlGH.Record.Direct
