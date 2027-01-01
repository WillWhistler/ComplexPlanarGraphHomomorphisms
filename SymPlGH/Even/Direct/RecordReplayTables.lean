module

public import SymPlGH.Even.Direct.RecordRecipeBuild
public import SymPlGH.Even.Direct.Compile.CompileProgramElim
/-!
# Tables for the replay programs

See Lemma 14.34. Two tables let the forward replay run as a program.
- **The length table.** The lengths of the expansions of all nodes, in one pass over the program
  (`lengthsFrom`, `len_eq_lengths`).
- **The address table.** The address map of the replay is the lookup in the newest-first list of its
  updates (`addrTable`, `tableAddr'`). The table replay (`replayT`) runs the same events on a program
  and a list, and agrees with the replay (`replayT_spec`, `decoReplay_addr_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-! ## The length table -/

/-! ## The address table -/

/-- The lookup in a newest-first table of updates, `0` when absent. -/
abbrev tableAddr' := @SymPlGH.Record.Direct.CompileProg.tableAddr

/-- The table address of a table headed by `(k, v)` updates the rest at `k`. -/
theorem tableAddr'_cons (t : List (ℕ × ℕ)) (k v : ℕ) :
    tableAddr' ((k,v) :: t) = Function.update (tableAddr' t) k v := by
  funext e
  by_cases h : e = k
  · subst h; simp [tableAddr', SymPlGH.Record.Direct.CompileProg.tableAddr, List.lookup]
  · have hb : (e == k) = false := by simp [h]
    simp [tableAddr', SymPlGH.Record.Direct.CompileProg.tableAddr, List.lookup, hb, Function.update_of_ne h]

/-- A replay state with its address map as a table. -/
abbrev TableState := DecoProgram × List (ℕ × ℕ)

/-- The replay state of a table state. -/
def TableState.toState (ts : TableState) : ReplayState := (ts.1,tableAddr' ts.2)

/-- Write over an interval, recording the new address of the ribbon in the table. -/
def writeT (ts : TableState) (pc : DecoProgram × ℕ) (iv : WiringInterval) : TableState :=
  let r := writeD ts.toState pc iv
  (r.1,(iv.1,r.2 iv.1) :: ts.2)

/-- Writing with tables agrees with writing on the state. -/
theorem writeT_spec (ts : TableState) (pc : DecoProgram × ℕ) (iv : WiringInterval) :
    (writeT ts pc iv).toState = writeD ts.toState pc iv := by
  unfold writeT TableState.toState
  rw [tableAddr'_cons]
  simp only [writeD, Function.update_self]

/-- Writing pieces with tables. -/
def writePiecesT : TableState → ℕ → List WiringInterval → TableState
  | ts, _, [] => ts
  | ts, r, o :: outs =>
      let t := pieceFrozen ts.1 r o.2.2 true
      let ts₁ := writeT ts t o
      let rest := pieceFrozen ts₁.1 r o.2.2 false
      writePiecesT (rest.1,ts₁.2) rest.2 outs

/-- Writing pieces with tables agrees with writing pieces on the state. -/
theorem writePiecesT_spec : ∀ (outs : List WiringInterval) (ts : TableState) (r : ℕ),
    (writePiecesT ts r outs).toState = writePiecesD ts.toState r outs
  | [], _, _ => rfl
  | o :: outs, ts, r => by
      have h1 := writeT_spec ts (pieceFrozen ts.1 r o.2.2 true) o
      have e1 : (writeT ts (pieceFrozen ts.1 r o.2.2 true) o).1 = (writeD ts.toState (pieceFrozen ts.1 r o.2.2 true) o).1 :=
        congrArg Prod.fst h1
      have e2 : tableAddr' (writeT ts (pieceFrozen ts.1 r o.2.2 true) o).2 =
          (writeD ts.toState (pieceFrozen ts.1 r o.2.2 true) o).2 := congrArg Prod.snd h1
      change (writePiecesT ((pieceFrozen (writeT ts (pieceFrozen ts.1 r o.2.2 true) o).1 r o.2.2 false).1,
        (writeT ts (pieceFrozen ts.1 r o.2.2 true) o).2)
        (pieceFrozen (writeT ts (pieceFrozen ts.1 r o.2.2 true) o).1 r o.2.2 false).2 outs).toState = _
      rw [writePiecesT_spec outs]
      simp only [TableState.toState]
      rw [e1, e2]
      rfl

/-- **One event on a table state** (as `stepD`). -/
def stepT (ts : TableState) (ev : WiringEvent) : TableState :=
  if ev.1 = WiringEvent.cut then
    match ev.2 with
    | [a,b,c] =>
        let sl := sliceD ts.toState a
        let ts₁ := writeT ts (pieceFrozen sl.1 sl.2 b.2.2 true) b
        writeT ts₁ (pieceFrozen ts₁.1 sl.2 b.2.2 false) c
    | _ => ts
  else if ev.1 = WiringEvent.join then
    match ev.2 with
    | [a,b,c] =>
        let sa := sliceD ts.toState a
        let sb := sliceD (sa.1,ts.toState.2) b
        writeT ts (DecoProgram.push sb.1 (.cat sa.2 sb.2)) c
    | _ => ts
  else if ev.1 = WiringEvent.turn then
    match ev.2 with
    | [a,b] =>
        let sa := sliceD ts.toState a
        writeT ts (DecoProgram.push sa.1 (.dual sa.2)) b
    | _ => ts
  else if ev.1 = WiringEvent.subdivide then
    match ev.2 with
    | a :: outs =>
        let sa := sliceD ts.toState a
        writePiecesT (sa.1,ts.2) sa.2 outs
    | _ => ts
  else if ev.1 = WiringEvent.continuation then
    match ev.2 with
    | [a,b] => writeT ts (sliceD ts.toState a) b
    | _ => ts
  else ts

/-- A replay step with tables agrees with the replay step on the state. -/
theorem stepT_spec (ts : TableState) (ev : WiringEvent) : (stepT ts ev).toState = stepD ts.toState ev := by
  obtain ⟨k,l⟩ := ev
  unfold stepT stepD
  split_ifs
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals try rfl
    simp only [cutD]
    rw [writeT_spec, writeT_spec]
    try rfl
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals try rfl
    simp only [joinD]
    rw [writeT_spec]
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals try rfl
    simp only [turnD]
    rw [writeT_spec]
  · rcases l with _ | ⟨a,outs⟩
    · rfl
    · simp only [subD]
      rw [writePiecesT_spec]
      try rfl
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals try rfl
    simp only [contD]
    rw [writeT_spec]
  · rfl

/-- The table replay of a record. -/
def replayT (ts : TableState) (record : List WiringEvent) : TableState := record.foldl stepT ts

/-- Replaying with tables agrees with replaying on the state. -/
theorem replayT_spec : ∀ (record : List WiringEvent) (ts : TableState),
    (replayT ts record).toState = replayD ts.toState record
  | [], _ => rfl
  | ev :: rest, ts => by
      change (replayT (stepT ts ev) rest).toState = replayD (stepD ts.toState ev) rest
      rw [replayT_spec rest, stepT_spec]

end SymPlGH.Record.Direct
