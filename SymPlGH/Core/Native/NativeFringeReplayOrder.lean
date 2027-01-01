module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Order the original fringes by shore

When a right fringe is encountered, replay it past the previously
encountered left fringes in reverse order. Earlier right fringes and
the original order within each shore are retained.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

/-- Each entry keeps the shore and the original fringe address. -/
abbrev FringeWord := List (Bool × ℕ)

/-- One interchange records the left and right addresses before
the swap in the current physical order. -/
def FringeInterchange (move : ℕ × ℕ) (before after : FringeWord) : Prop :=
  ∃ start tail : FringeWord,
    before = start ++ [(false,move.1),(true,move.2)] ++ tail ∧
    after = start ++ [(true,move.2),(false,move.1)] ++ tail

/-- An ordered interchange tape with adjacent endpoints at every step. -/
inductive FringeReplay : List (ℕ × ℕ) → FringeWord → FringeWord → Prop
  | nil (word : FringeWord) : FringeReplay [] word word
  | cons {move : ℕ × ℕ} {tape : List (ℕ × ℕ)} {before middle after : FringeWord}
      (first : FringeInterchange move before middle) (rest : FringeReplay tape middle after) :
      FringeReplay (move :: tape) before after

namespace FringeReplay

/-- Fringe replays compose: replaying one tape and then the next replays their concatenation. -/
theorem append {tape next : List (ℕ × ℕ)} {before middle after : FringeWord}
    (first : FringeReplay tape before middle) (rest : FringeReplay next middle after) :
    FringeReplay (tape ++ next) before after := by
  induction first with
  | nil => exact rest
  | cons step _ ih => exact .cons step (ih rest)

/-- A replay extends by a common suffix. -/
theorem append_suffix {tape : List (ℕ × ℕ)} {before after : FringeWord}
    (replay : FringeReplay tape before after) (added : FringeWord) :
    FringeReplay tape (before ++ added) (after ++ added) := by
  induction replay with
  | nil word => exact .nil (word ++ added)
  | cons interchange _ ih =>
    obtain ⟨start,tail,beforeEq,middleEq⟩ := interchange
    exact .cons ⟨start,tail ++ added,by simp [beforeEq,List.append_assoc],by simp [middleEq,List.append_assoc]⟩ ih

end FringeReplay

def leftSites (addresses : List ℕ) : FringeWord := addresses.map fun a => (false,a)
def rightSites (addresses : List ℕ) : FringeWord := addresses.map fun a => (true,a)

private theorem move_right_across_left (start : FringeWord) (left : List ℕ) (right : ℕ) :
    FringeReplay (left.reverse.map fun a => (a,right))
      (start ++ leftSites left ++ [(true,right)]) (start ++ [(true,right)] ++ leftSites left) := by
  induction left generalizing start with
  | nil => simp [leftSites,FringeReplay.nil]
  | cons a left ih =>
    have previous := ih (start ++ [(false,a)])
    have swap : FringeInterchange (a,right)
        ((start ++ [(false,a)]) ++ [(true,right)] ++ leftSites left)
        (start ++ [(true,right)] ++ leftSites (a::left)) :=
      ⟨start,leftSites left,by simp [List.append_assoc],by simp [leftSites,List.append_assoc]⟩
    have single : FringeReplay [(a,right)] _ _ := .cons swap (.nil _)
    simpa [leftSites,List.append_assoc] using previous.append single

/-- The left addresses, right addresses and accumulated adjacent replay tape. -/
abbrev FringeSortState := (List ℕ × List ℕ) × List (ℕ × ℕ)

/-- The fringe word of a sort state: the right sites followed by the left sites. -/
def FringeSortState.word (state : FringeSortState) : FringeWord :=
  rightSites state.1.2 ++ leftSites state.1.1

/-- The moves made when adding a fringe entry: a right entry passes every left site so far. -/
def FringeSortState.moves (state : FringeSortState) (entry : Bool × ℕ) : List (ℕ × ℕ) :=
  if entry.1 then state.1.1.reverse.map fun a => (a,entry.2) else []

/-- Add a fringe entry to the sort state on its shore. -/
def FringeSortState.add (state : FringeSortState) (entry : Bool × ℕ) : FringeSortState :=
  (if entry.1 then (state.1.1,state.1.2 ++ [entry.2]) else (state.1.1 ++ [entry.2],state.1.2),
    state.2 ++ state.moves entry)

/-- Adding an entry to the sort state is a replay. -/
theorem FringeSortState.add_replay (state : FringeSortState) (entry : Bool × ℕ) :
    FringeReplay (state.moves entry) (state.word ++ [entry]) (state.add entry).word := by
  obtain ⟨side,address⟩ := entry
  cases side
  · simpa [FringeSortState.add,FringeSortState.moves,FringeSortState.word,leftSites,List.append_assoc]
      using FringeReplay.nil (state.word ++ [(false,address)])
  · simpa [FringeSortState.add,FringeSortState.moves,FringeSortState.word,rightSites,List.append_assoc]
      using move_right_across_left (rightSites state.1.2) state.1.1 address

/-- Start from empty groups and use one pass over the literal fringe word. -/
def sortFringes (word : FringeWord) : FringeSortState := word.foldl FringeSortState.add (([],[]),[])

private theorem fold_add_replays (word : FringeWord) (state : FringeSortState) :
    let final := word.foldl FringeSortState.add state
    ∃ suffix, final.2 = state.2 ++ suffix ∧ FringeReplay suffix (state.word ++ word) final.word := by
  induction word generalizing state with
  | nil => exact ⟨[],by simp,by simpa using FringeReplay.nil state.word⟩
  | cons entry tail ih =>
    obtain ⟨suffix,exactTail,replay⟩ := ih (state.add entry)
    refine ⟨state.moves entry ++ suffix,?_ ,?_⟩
    · simpa only [List.foldl_cons,FringeSortState.add,List.append_assoc] using exactTail
    · have withTail := (state.add_replay entry).append_suffix tail
      simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using withTail.append replay

/-- The selected interchanges really occur at adjacent slots on
the original word and produce the stable partition. -/
theorem sortFringes_replays (word : FringeWord) :
    FringeReplay (sortFringes word).2 word (sortFringes word).word := by
  obtain ⟨suffix,write,replay⟩ := fold_add_replays word (([],[]),[])
  have exactTape : (sortFringes word).2 = suffix := by simpa only [sortFringes,List.nil_append] using write
  rw [exactTape]
  simpa only [sortFringes,FringeSortState.word,rightSites,leftSites,List.map_nil,List.nil_append] using replay

/-- The fringe sort fold partitions the word. -/
theorem fold_add_partition (word : FringeWord) (state : FringeSortState) :
    let final := word.foldl FringeSortState.add state
    final.1.1 = state.1.1 ++ (word.filter fun e => !e.1).map Prod.snd ∧
    final.1.2 = state.1.2 ++ (word.filter Prod.fst).map Prod.snd := by
  induction word generalizing state with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨side,address⟩ := entry
    cases side
    · simpa [FringeSortState.add,List.append_assoc] using ih (state.add (false,address))
    · simpa [FringeSortState.add,List.append_assoc] using ih (state.add (true,address))

/-- If the first list of the state plus the word has length at most `limit`, folding the word into
    the sort state adds at most `word.length * limit` moves. -/
theorem fold_add_moves_le (word : FringeWord) (state : FringeSortState) (limit : ℕ)
    (length : state.1.1.length + word.length ≤ limit) :
    (word.foldl FringeSortState.add state).2.length ≤ state.2.length + word.length * limit := by
  induction word generalizing state with
  | nil => simp
  | cons entry tail ih =>
    have nextLength : (state.add entry).1.1.length + tail.length ≤ limit := by
      rcases entry with ⟨side,address⟩
      cases side <;> simp [FringeSortState.add] at * <;> omega
    have nextMoves : (state.add entry).2.length ≤ state.2.length + limit := by
      rcases entry with ⟨side,address⟩
      cases side
      · simp [FringeSortState.add,FringeSortState.moves]
      · simp [FringeSortState.add,FringeSortState.moves]
        omega
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (ih (state.add entry) nextLength) (by omega)

end SymPlGH.NativeOwner
