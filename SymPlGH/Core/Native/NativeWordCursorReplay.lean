module

public import SymPlGH.Core.Native.NativeWordCursor

/-!
# Numeric replay of a word cursor

The numeric tape starts at the selected end of a word. It records
the untouched sibling of every concatenation and each dual on the
path back to the root. The writer emits only the new instructions.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordDag

variable {A : Type*}

/-- The literal instruction roster with the original numeric addresses. -/
def code : {n : ℕ} → WordDag A n → List (WordNode A ℕ)
  | _, .nil => []
  | _, .push old node => old.code ++ [node.map Fin.val]

/-- Pushing a node onto a word graph appends that node to its code. -/
@[simp]
theorem code_push {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n)) :
    (d.push node).code = d.code ++ [node.map Fin.val] := rfl

/-- The numeric code of a word table has one entry per node. -/
@[simp]
theorem code_length {n : ℕ} (d : WordDag A n) : d.code.length = n := by
  induction d with
  | nil => rfl
  | push old node ih => simp [ih]

end WordDag

namespace WordCursor

/-- The opcode bit distinguishes a dual from a concatenation.
A concatenation keeps the side and address of the untouched sibling. -/
abbrev Frame := Bool × (Bool × ℕ)

/-- Fresh node instructions refer either to two subwords or to one dual. -/
abbrev NewNode := (ℕ × ℕ) ⊕ ℕ

/-- The next free address, the two current piece addresses, and
the new instructions in append order. -/
abbrev Replay := ℕ × (ℕ × ℕ) × List NewNode

/-- The word node of a new-node record: a concatenation or a dual. -/
def NewNode.instruction (A : Type*) : NewNode → WordNode A ℕ
  | .inl (i,j) => .cat i j
  | .inr i => .dual i

/-- One step uses only addresses and appends at most two nodes. -/
def replayStep (state : Replay) (frame : Frame) : Replay :=
  let (next, (left, right), written) := state
  match frame with
  | (false, true, sibling) => (next+1, (next, right), written ++ [.inl (sibling,left)])
  | (false, false, sibling) => (next+1, (left, next), written ++ [.inl (right,sibling)])
  | (true, _, _) => (next+2, (next,next+1), written ++ [.inr right, .inr left])

variable {A : Type*} {n : ℕ} {d : WordDag A n}

/-- The initial pair at the bottom of the cursor and the upward
steps. No semantic word expansion is used in reading this tape. -/
def tape (empty : Fin n) : {i : Fin n} → WordCursor d i → (ℕ × ℕ) × List Frame
  | _, .before i => ((empty.val, i.val), [])
  | _, .after i => ((i.val, empty.val), [])
  | _, @catLeft _ _ _ _ _ k _ tail =>
    let t := tape empty tail
    (t.1, t.2 ++ [(false,false,k.val)])
  | _, @catRight _ _ _ _ j _ _ tail =>
    let t := tape empty tail
    (t.1, t.2 ++ [(false,true,j.val)])
  | _, .dual _ tail =>
    let t := tape empty tail
    (t.1, t.2 ++ [(true,false,0)])

/-- Replay a list of frames from an initial state. -/
def replay (n : ℕ) (t : (ℕ × ℕ) × List Frame) : Replay :=
  t.2.foldl replayStep (n, t.1, [])

end WordCursor
end SymPlGH.NativeOwner
