module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Assembly.Sheet

/-!
# Pinned one-face evaluation of a matrix and of a sheet

Section 48 (the criterion: evaluation of `Z_M(G; τ)` on connected plane
graphs with arbitrarily many prescribed colours on one face, for each periodic
sheet).

* `encodePinnedFaceInput`: the input word of a pinned plane input: its graph
  code, its rotation rows, the face dart and the list of pins. The proofs of
  validity, connectivity, genus zero and cofaciality carry no bits.
* `PinnedOneFaceEvaluation P`: the pinned value `Z_M(G; τ)` is computed in
  polynomial time from that word.
* `PinnedSheetEvaluation S`: the same for the public matrix of an edge
  problem: the matrix itself in ordinary mode, the bipartite double of the
  block in sorted mode.
* `PinnedShoreInput`, `shorePinnedValue`, `ShorePinnedEvaluation`: a pinned
  plane input with a shore at every vertex, and the value of a rectangular
  block on it: left vertices take left colours, right vertices right
  colours, and every edge contributes the block entry of its two ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

/-! ### The input word -/

/-- A dart `(e, b)` as the pair of the edge index and the side. -/
def encodeDart {m : ℕ} (a : PlanarHom.MultiGraph.Kasteleyn.Dart (Fin m)) : List Alphabet :=
  encodePair encodeNat encodeBool (a.1.val, a.2)

/-- The input word of a pinned plane input: the graph code (vertex count in
unary, edge list), the rotation row of every vertex, the face dart, and the
pins as pairs of a vertex and a colour. -/
def encodePinnedFaceInput {q : ℕ} (input : PinnedFaceInput q) : List Alphabet :=
  encodePair encodeGraphCode
    (encodePair (encodeList (encodeList encodeDart))
      (encodePair encodeDart (encodeList (encodePair encodeNat encodeNat))))
    (input.graph, (List.ofFn input.rotation.row,
      (input.face, input.pins.map fun p => (p.1.val, p.2.val))))

/-! ### Pinned evaluation -/

/-- **Pinned one-face evaluation** (Section 48, the hypothesis of the
one-face theorem): the value `Z_M(G; τ)` of a connected plane multigraph with
arbitrarily many prescribed colours at vertices of one face is computed in
polynomial time. -/
def PinnedOneFaceEvaluation {q : ℕ} (P : Presentation q) : Prop :=
  PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedFaceInput
    (encodeValue P.field) (pinnedValue P)

/-- **Pinned one-face evaluation of a sheet** (Section 48): pinned
one-face evaluation of the public matrix of the edge problem, the matrix in
ordinary mode and the bipartite double of the block in sorted mode. -/
def PinnedSheetEvaluation (S : SymPlGH.Assembly.EdgeProblem) : Prop :=
  PinnedOneFaceEvaluation S.member.2

/-! ### Pinned inputs with shores -/

/-- A pinned plane input whose vertices carry a shore: `true` for the left
shore, `false` for the right one. Pins name colours of the bipartite double
on `l + r` colours. -/
structure PinnedShoreInput (l r : ℕ) where
  input : PinnedFaceInput (l + r)
  shore : Fin input.graph.vertices → Bool

/-- The left shore of the colours `Fin (l + r)` of the bipartite double. -/
def isLeftColour {l r : ℕ} (c : Fin (l + r)) : Bool :=
  (finSumFinEquiv.symm c).isLeft

open scoped Classical in
/-- The value of a rectangular block `B` on a pinned input with shores: the
sum over the colourings that put left colours on left vertices and right
colours on right vertices and agree with the pins, of the product of one
entry of the bipartite double per edge occurrence. An edge inside one shore
contributes zero. -/
def shorePinnedValue {l r : ℕ} {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) : K :=
  ∑ σ : Fin input.input.graph.vertices → Fin (l + r),
    if (∀ p ∈ input.input.pins, σ p.1 = p.2) ∧ ∀ v, isLeftColour (σ v) = input.shore v then
      ∏ e : Fin input.input.graph.edges.length,
        SymPlGH.TwoSorted.symmetricBlock B
          (σ ((codeGraph input.input.graph input.input.valid).src e))
          (σ ((codeGraph input.input.graph input.input.valid).dst e))
    else 0

/-- The shore of the vertices as the list of pairs `(v, 1)` for the left
vertices and `(v, 0)` for the right ones. -/
def shorePairs {n : ℕ} (shore : Fin n → Bool) : List (ℕ × ℕ) :=
  List.ofFn fun v => (v.val, if shore v then 1 else 0)

/-- The input word of a pinned input with shores: the input word of the pinned
input and the list of the shore pairs of its vertices. -/
def encodePinnedShoreInput {l r : ℕ} (input : PinnedShoreInput l r) : List Alphabet :=
  encodePair encodePinnedFaceInput (encodeList (encodePair encodeNat encodeNat))
    (input.input, shorePairs input.shore)

/-- **Pinned one-face evaluation with shores** of a rectangular block over a
fixed exact field: `shorePinnedValue` is computed in polynomial time. -/
def ShorePinnedEvaluation {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    Prop :=
  PlanarCounting.Statement.HasPolynomialTimeAlgorithm encodePinnedShoreInput
    (encodeValue F) (shorePinnedValue B)

end SymPlGH.Paper.Witnesses
