module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Indexed old-word programs

A node references only previously written nodes. The ordered word
read is used for correctness. Concatenation and duality store
addresses and leave the previous nodes in place.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

/-- One instruction of a word program. A leaf retains its orientation. -/
inductive WordNode (A I : Type*) where
  | empty
  | letter (label : A) (dual : Bool)
  | cat (left right : I)
  | dual (of : I)

namespace WordNode

variable {A I J : Type*}

/-- Rename the operand indices of a word node. -/
def map (f : I → J) : WordNode A I → WordNode A J
  | .empty => .empty
  | .letter a orientation => .letter a orientation
  | .cat x y => .cat (f x) (f y)
  | .dual x => .dual (f x)

/-- The ordered dual reverses the word and every orientation. -/
def dualWord (w : List (A × Bool)) : List (A × Bool) :=
  w.reverse.map fun (a, flipped) => (a, !flipped)

/-- The dual of a concatenation is the concatenation of the duals in reverse order. -/
@[simp]
theorem dualWord_append (x y : List (A × Bool)) :
    dualWord (x ++ y) = dualWord y ++ dualWord x := by
  simp [dualWord]

/-- The oriented letter word of a node, given the words of its operands. -/
def read (before : I → List (A × Bool)) : WordNode A I → List (A × Bool)
  | .empty => []
  | .letter a orientation => [(a, orientation)]
  | .cat x y => before x ++ before y
  | .dual x => dualWord (before x)

/-- Reading a node with renamed references reads the node over the renamed words. -/
@[simp]
theorem read_map (f : I → J) (before : J → List (A × Bool)) (node : WordNode A I) :
    read before (node.map f) = read (before ∘ f) node := by
  cases node <;> rfl

end WordNode

/-- A topologically ordered array of word instructions. Each
new node is allowed to refer to any earlier address. -/
inductive WordDag (A : Type*) : ℕ → Type _ where
  | nil : WordDag A 0
  | push {n} (first : WordDag A n) (node : WordNode A (Fin n)) : WordDag A (n+1)

namespace WordDag

variable {A : Type*}

/-- Read a node with its operand addresses in the whole program. -/
def node : {n : ℕ} → WordDag A n → Fin n → WordNode A (Fin n)
  | _, .nil, i => i.elim0
  | _, .push d k, i => Fin.lastCases (k.map Fin.castSucc)
      (fun j => (node d j).map Fin.castSucc) i

/-- Denote a word without using its expansion as program input. -/
def read : {n : ℕ} → WordDag A n → Fin n → List (A × Bool)
  | _, .nil, i => i.elim0
  | _, .push d k, i => Fin.lastCases (k.read (read d)) (read d) i

variable {n : ℕ} (d : WordDag A n) (k : WordNode A (Fin n))

/-- Pushing a node keeps the old nodes, with references lifted. -/
@[simp]
theorem node_push_castSucc (i : Fin n) :
    (d.push k).node i.castSucc = (d.node i).map Fin.castSucc := by
  simp [node]

/-- The last node after a push is the pushed node. -/
@[simp]
theorem node_push_last : (d.push k).node (Fin.last n) = k.map Fin.castSucc := by
  simp [node]

/-- Pushing a node does not change the words of the old addresses. -/
@[simp]
theorem read_push_castSucc (i : Fin n) : (d.push k).read i.castSucc = d.read i := by
  simp [read]

/-- The word at the pushed address is read from the pushed node over the old words. -/
@[simp]
theorem read_push_last : (d.push k).read (Fin.last n) = k.read d.read := by
  simp [read]

end WordDag
end SymPlGH.NativeOwner
