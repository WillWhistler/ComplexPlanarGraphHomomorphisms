module

public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Binary trees of intervals over a word

See Section 14.

A binary tree of intervals over a word: its leaves carry consecutive subwords, and the word of a node is the
concatenation of the words of its two children (`ITree.word`); it is the concatenation of the words of the leaves
from left to right (`ITree.word_eq_flatten_leaves`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **A binary tree of intervals over a word**: leaves carry words, a node the concatenation of its two children. -/
inductive ITree (p : ℕ) : Type
  | leaf (w : List (Fin p)) : ITree p
  | node (l r : ITree p) : ITree p
  deriving DecidableEq

namespace ITree

variable {p : ℕ}

/-- The word of a tree of intervals. -/
def word : ITree p → List (Fin p)
  | leaf w => w
  | node l r => l.word ++ r.word

/-- The word of a leaf is its interval word. -/
@[simp] theorem word_leaf (w : List (Fin p)) : (leaf w).word = w := rfl

/-- The word of a node is the word of its left subtree followed by that of its right subtree. -/
@[simp] theorem word_node (l r : ITree p) : (node l r).word = l.word ++ r.word := rfl

/-- The words of the leaves, from left to right. -/
def leaves : ITree p → List (List (Fin p))
  | leaf w => [w]
  | node l r => l.leaves ++ r.leaves

/-! ## The list code of a tree -/

/-- **The list code of a tree of intervals**, in preorder: `none` for a node, `some w` for a leaf with its word
read as natural numbers. -/
def code : ITree p → List (Option (List ℕ))
  | leaf w => [some (w.map Fin.val)]
  | node l r => none :: (l.code ++ r.code)

/-- A natural number read as a piece, if it is one. -/
def toPiece (p : ℕ) (k : ℕ) : Option (Fin p) := if h : k < p then some ⟨k, h⟩ else none

/-- Reading a tree from the front of a list code, reading at most as many entries as the bound. -/
def decodeAux : ℕ → List (Option (List ℕ)) → Option (ITree p × List (Option (List ℕ)))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, some w :: rest => (w.mapM (toPiece p)).map fun w' => (leaf w', rest)
  | n + 1, none :: rest =>
      match decodeAux n rest with
      | none => none
      | some (l, rest₁) =>
        match decodeAux n rest₁ with
        | none => none
        | some (r, rest₂) => some (node l r, rest₂)

/-- **The tree of a list code**: the tree read from the whole list, if the list is the code of a tree. -/
def decode (c : List (Option (List ℕ))) : Option (ITree p) :=
  match decodeAux c.length c with
  | some (t, []) => some t
  | _ => none

end ITree

end SymPlGH.Evaluation.Odd.Record
