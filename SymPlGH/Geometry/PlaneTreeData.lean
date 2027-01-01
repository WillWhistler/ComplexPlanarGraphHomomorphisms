module

public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product

/-!
# A plane spanning tree as a walk, with the cap order of its off-tree edges

Lemma 17.22 (cutting along a thickened spanning tree gives a
tree with a noncrossing matching of leaves; innermost pairs are removed in linear order by the
standard caps), Section 13 and Lemma 15.7.

This file states the data a record compiler reads from a connected two-sorted input
(`GraphCode`, left vertices `(false, i)`, right vertices `(true, j)`, edge `e` from the left
vertex `(edges[e]).1` to the right vertex `(edges[e]).2`):

* the **walk** (`PlaneTreeCode`): a root vertex and the contour walk of a spanning tree from the
  root, one step per dart: `down e` crosses the tree edge `e` away from the root, `up` returns
  across the tree edge to the parent, `leg e` passes an end of the off-tree edge `e` at the
  current vertex; the steps at a vertex come in the rotation order of the drawing;
* the **cap order**: the off-tree edges in the order in which their two legs are removed from
  the word of legs, each time two adjacent entries.

`walkRun` replays a walk (`WalkState`: the stack of the current path, the vertices in the order
they are entered, the legs met, the tree edges); `capRun` replays a cap order on a word of
legs. `PlaneTreeCorrect g code`: the walk replays from the root and returns to it, enters every
vertex exactly once, crosses each tree edge once, meets each off-tree edge once at each of its
ends, and the cap order empties the word of legs. Planarity of the drawing is what makes the
cap order exist (the leg word is noncrossing); the record value identity uses only
`PlaneTreeCorrect`.

`PlaneTreeProgram enc graph`: a program of the embedded language printing a correct plane tree
code for the graph of every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

/-- A vertex code: `(false, i)` the left vertex `i`, `(true, j)` the right vertex `j`. -/
abbrev VertexCode := Bool × ℕ

/-- The vertex codes of a graph, left vertices first. -/
def vertexCodes (g : GraphCode) : List VertexCode :=
  (List.range g.leftVertices).map (fun i => (false, i)) ++
    (List.range g.rightVertices).map (fun j => (true, j))

/-- The other end of the edge `e` from the vertex `v` (none if `v` is not an end of `e`). -/
def farEnd (g : GraphCode) (e : ℕ) (v : VertexCode) : Option VertexCode :=
  match g.edges[e]? with
  | some (a, b) =>
      if v = (false, a) then some (true, b) else if v = (true, b) then some (false, a) else none
  | none => none

/-- The two ends of an edge as legs, left end first. -/
def edgeLegs (g : GraphCode) (e : ℕ) : List (ℕ × VertexCode) :=
  match g.edges[e]? with
  | some (a, b) => [(e, (false, a)), (e, (true, b))]
  | none => []

/-- One step of the walk: `down e` (tag `0`), `up` (tag `1`), `leg e` (tag `2`). -/
abbrev WalkStep := ℕ × ℕ

/-- The printed plane tree code: the root, the walk and the cap order. -/
abbrev PlaneTreeCode := VertexCode × List WalkStep × List ℕ

/-- The state of the walk: the path from the current vertex (head) to the root, the vertices in
the order they are entered, the legs met (edge and vertex), the tree edges crossed down. -/
structure WalkState where
  stack : List VertexCode
  entered : List VertexCode
  legs : List (ℕ × VertexCode)
  downs : List ℕ

/-- The state at the start of the walk from a root. -/
def WalkState.init (root : VertexCode) : WalkState where
  stack := [root]
  entered := [root]
  legs := []
  downs := []

/-- One step of the walk (none on an illegal step). -/
def walkStep (g : GraphCode) (st : WalkState) (step : WalkStep) : Option WalkState :=
  match step.1, st.stack with
  | 0, v :: rest =>
      (farEnd g step.2 v).map fun w =>
        { st with stack := w :: v :: rest, entered := st.entered ++ [w],
                  downs := st.downs ++ [step.2] }
  | 1, _ :: u :: rest => some { st with stack := u :: rest }
  | 2, v :: _ =>
      (farEnd g step.2 v).map fun _ => { st with legs := st.legs ++ [(step.2, v)] }
  | _, _ => none

/-- Replay a walk. -/
def walkRun (g : GraphCode) : WalkState → List WalkStep → Option WalkState
  | st, [] => some st
  | st, step :: rest => (walkStep g st step).bind fun st' => walkRun g st' rest

/-- Remove the two legs of the edge `e`, which must be adjacent (none otherwise). -/
def capStep (word : List (ℕ × VertexCode)) (e : ℕ) : Option (List (ℕ × VertexCode)) :=
  let i := word.findIdx fun x => x.1 = e
  match word[i + 1]? with
  | some x => if x.1 = e ∧ i < word.length then some ((word.eraseIdx i).eraseIdx i) else none
  | none => none

/-- Replay a cap order on a word of legs. -/
def capRun : List (ℕ × VertexCode) → List ℕ → Option (List (ℕ × VertexCode))
  | word, [] => some word
  | word, e :: rest => (capStep word e).bind fun word' => capRun word' rest

/-- **Correctness of a plane tree code** for the graph `g`. -/
structure PlaneTreeCorrect (g : GraphCode) (code : PlaneTreeCode) : Prop where
  /-- The walk replays from the root. -/
  replays : (walkRun g (WalkState.init code.1) code.2.1).isSome
  /-- The walk returns to the root. -/
  returns : ∀ st, walkRun g (WalkState.init code.1) code.2.1 = some st → st.stack = [code.1]
  /-- Every vertex is entered exactly once. -/
  entered : ∀ st, walkRun g (WalkState.init code.1) code.2.1 = some st →
    st.entered.Perm (vertexCodes g)
  /-- Each tree edge is crossed down once. -/
  downs_nodup : ∀ st, walkRun g (WalkState.init code.1) code.2.1 = some st → st.downs.Nodup
  /-- Each off-tree edge is met once at each end, and no tree edge is met as a leg. -/
  legs : ∀ st, walkRun g (WalkState.init code.1) code.2.1 = some st →
    st.legs.Perm (((List.range g.edges.length).filter fun e => e ∉ st.downs).flatMap
      (edgeLegs g))
  /-- The cap order removes adjacent legs down to the empty word. -/
  caps : ∀ st, walkRun g (WalkState.init code.1) code.2.1 = some st →
    capRun st.legs code.2.2 = some []

/-- The encoding of plane tree codes. -/
def planeTreeCodeBits : BitEncoding PlaneTreeCode :=
  prodBitEncoding (prodBitEncoding boolBitEncoding natBitEncoding)
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding))

/-- **The plane tree program** (Lemmas 17.22 and 15.7 and Section 13): on inputs `X` with
encoding `enc` and graph `graph x`, a program printing a correct plane tree code of the graph. -/
structure PlaneTreeProgram {X : Type} (enc : BitEncoding X) (graph : X → GraphCode) where
  program : Program X PlaneTreeCode enc planeTreeCodeBits
  correct : ∀ x, PlaneTreeCorrect (graph x) (program.run x)

end SymPlGH.Geometry
