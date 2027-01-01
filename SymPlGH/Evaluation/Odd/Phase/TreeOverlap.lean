module

public import SymPlGH.Evaluation.Odd.Overlap.ProductOverlap

/-!
# Bounded tensor trees

Lemma 15.24, the hypothesis on the trees: `u, v : R → T` are physical bimodule maps, given by
bounded tensor trees on consecutive intervals (the curried subtrees have bounded-dimensional input
and a consecutive output subword, each node composing boundedly many of them by a fixed bounded
map).

* `TreeAlphabet S`: the fixed bounded tensors of the trees over a letter alphabet `S`: edge types
  with their dimensions, a root edge type, and node types, each with its input edge type, its
  ordered outputs (letters and child edges) and its coefficients.
* A tree is written as the list of its node types in preorder; `evalTree` evaluates it by a
  stack, returning its leaf word and its coordinates `(i, leaf indices) ↦ value`.
* `treeAt`: the value of a tree read at an assignment of its leaf word.

The coefficient of two trees and its program are in `Phase/PhysicalTrees.lean`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- The fixed bounded tensors of the trees of Lemma 15.24 over the letter alphabet `S`. -/
structure TreeAlphabet (L : ExactFieldPresentation) (S : SiteAlphabet) where
  edges : ℕ
  edgeDim : Fin edges → ℕ
  root : Fin edges
  nodes : ℕ
  input : Fin nodes → Fin edges
  outputs : Fin nodes → List (Fin S.types ⊕ Fin edges)
  coeff : Fin nodes → ℕ → List ℕ → L.K

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A subtree value: its input edge type, its leaf word, and its coordinates. -/
abbrev SubtreeValue (L : ExactFieldPresentation) (S : SiteAlphabet) (edges : ℕ) :=
  Fin edges × List (Fin S.types) × (ℕ → List ℕ → L.K)

/-- The coordinates of a node from those of its children, the outputs read in order: a
letter output consumes one leaf index, a child edge output sums over its index and consumes
the leaf indices of its child. -/
def nodeCoordinates (T : TreeAlphabet L S) (k : Fin T.nodes) (i : ℕ) :
    List ℕ → List (Fin S.types ⊕ Fin T.edges) → List (SubtreeValue L S T.edges) → List ℕ → L.K
  | pre, [], _, _ => T.coeff k i pre
  | pre, .inl _ :: outs, children, leaves =>
      nodeCoordinates T k i (pre ++ [leaves.headD 0]) outs children leaves.tail
  | pre, .inr e :: outs, children, leaves =>
      match children with
      | [] => 0
      | child :: rest =>
          ∑ j : Fin (T.edgeDim e),
            child.2.2 j (leaves.take child.2.1.length) *
              nodeCoordinates T k i (pre ++ [j.val]) outs rest (leaves.drop child.2.1.length)

/-- The leaf word of a node from the leaf words of its children. -/
def nodeWord (T : TreeAlphabet L S) :
    List (Fin S.types ⊕ Fin T.edges) → List (SubtreeValue L S T.edges) → List (Fin S.types)
  | [], _ => []
  | .inl a :: outs, children => a :: nodeWord T outs children
  | .inr _ :: outs, [] => nodeWord T outs []
  | .inr _ :: outs, child :: rest => child.2.1 ++ nodeWord T outs rest

/-- The number of child edges of a node type. -/
def childCount (T : TreeAlphabet L S) (k : Fin T.nodes) : ℕ :=
  ((T.outputs k).filter Sum.isRight).length

/-- One step of the stack evaluation: a node takes its children from the top of the stack,
first child on top, and checks their input edge types. -/
def stackStep (T : TreeAlphabet L S) (stack : Option (List (SubtreeValue L S T.edges)))
    (k : Fin T.nodes) : Option (List (SubtreeValue L S T.edges)) :=
  stack.bind fun st =>
    let children := st.take (childCount T k)
    if children.length = childCount T k ∧
        children.map Prod.fst = ((T.outputs k).filterMap Sum.getRight?) then
      some ((T.input k, nodeWord T (T.outputs k) children,
        fun i leaves => nodeCoordinates T k i [] (T.outputs k) children leaves) ::
          st.drop (childCount T k))
    else none

/-- **Evaluation of a tree** given by its node types in preorder: `some` of its root value
exactly when the list is one well-typed tree. -/
def evalTree (T : TreeAlphabet L S) (preorder : List (Fin T.nodes)) :
    Option (SubtreeValue L S T.edges) :=
  match preorder.reverse.foldl (stackStep T) (some []) with
  | some [value] => some value
  | _ => none

/-- The tree value read at an assignment of the word. -/
def treeAt {edges : ℕ} (value : SubtreeValue L S edges) {word : List (Fin S.types)} (i : ℕ)
    (x : Overlap.Assignment (S := S) word) : L.K :=
  value.2.2 i ((List.range word.length).map (letterAt x))

end SymPlGH.Evaluation.Odd.Phase
