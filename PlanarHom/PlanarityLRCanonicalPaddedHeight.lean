module

public import PlanarHom.PlanarityLRSelectedTreeContourRanks
public import PlanarHom.PlanarityLRFullHeightPaddedTree
public import PlanarHom.PlaneDrawingLayeredMonotoneOrder

/-!
# Canonical vertical ranks for the padded DFS component

Use the full contour rank of a port along its entire padded leg. Use the
incoming parent-tree dart as the rank of a nonroot original vertex. The root
uses the canonical start dart. These choices put every port at the exact
height required by the full-contour matching drawing.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityDepthFirstSearch PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length)) (bits : List Bool)

/-- The full-contour rank attached to each vertex of the actual padded
selected-tree component. -/
def componentCanonicalPaddedHeight :
    (NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) → ℝ
  | .inl p => componentFullHeight g hg bits base p.val
  | .inr (.inl v) => componentFullHeight g hg bits base
      (componentVertexAnchor g hg base bits v)
  | .inr (.inr pk) => componentFullHeight g hg bits base pk.val.1.val

/-- The contour dart whose full rank supplies each vertical coordinate. -/
def componentCanonicalPaddedDart :
    (NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) →
      Dart (Fin g.edges.length)
  | .inl p => p.val
  | .inr (.inl v) => componentVertexAnchor g hg base bits v
  | .inr (.inr pk) => pk.val.1.val

theorem componentCanonicalPaddedDart_mem_fullWord
    (u : NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) :
    componentCanonicalPaddedDart g hg base (decideAligned g).2 u ∈
      componentFullWord g hg (decideAligned g).2 base := by
  rcases u with p | v
  · exact mem_componentFullWord_of_port g hg (decideAligned g).2 base
      p.property
  · rcases v with v | pk
    · exact componentVertexAnchor_mem_fullWord g hg base
        (decideAligned g).2 v
    · exact mem_componentFullWord_of_port g hg (decideAligned g).2 base
        pk.val.1.property

theorem componentCanonicalPaddedHeight_eq_fullHeight
    (u : NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) :
    componentCanonicalPaddedHeight g hg base bits u =
      componentFullHeight g hg bits base
        (componentCanonicalPaddedDart g hg base bits u) := by
  rcases u with p | v
  · rfl
  · rcases v with v | pk <;> rfl

@[simp] theorem componentCanonicalPaddedHeight_port
    (p : NonTreePort g hg base) :
    componentCanonicalPaddedHeight g hg base bits (.inl p) =
      componentFullHeight g hg bits base p.val := rfl

@[simp] theorem componentCanonicalPaddedHeight_original
    (v : componentTreeVertex g base) :
    componentCanonicalPaddedHeight g hg base bits (.inr (.inl v)) =
      componentFullHeight g hg bits base
        (componentVertexAnchor g hg base bits v) := rfl

@[simp] theorem componentCanonicalPaddedHeight_legNode
    (pk : MultiGraph.paddedLegNode
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices) :
    componentCanonicalPaddedHeight g hg base bits (.inr (.inr pk)) =
      componentFullHeight g hg bits base pk.val.1.val := rfl

/-- A nonroot anchor is the incoming side of an actual selected-tree edge. -/
theorem componentVertexAnchor_tree_of_pos
    (v : componentTreeVertex g base)
    (hpos : 0 < componentTreeDepth g base v) :
    isTree g (componentVertexAnchor g hg base bits v).1.val = true := by
  have hp := parentEdge_tree g hg v.val.isLt hpos
  change 0 < height g v.val.val at hpos
  rw [componentVertexAnchor, dite_eq_left hpos]
  exact hp.1

private theorem componentVertexAnchor_ne_legPort
    (v : componentTreeVertex g base)
    (pk : MultiGraph.paddedLegNode
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hd : componentTreeDepth g base v = pk.val.2) :
    componentVertexAnchor g hg base (decideAligned g).2 v ≠
      pk.val.1.val := by
  have hpos : 0 < componentTreeDepth g base v := by
    have hk := pk.property.1
    omega
  have htree := componentVertexAnchor_tree_of_pos g hg base
    (decideAligned g).2 v hpos
  have hport : isTree g pk.val.1.val.1.val = false :=
    ((mem_componentPortWord g hg (decideAligned g).2 base
      pk.val.1.val).mp pk.val.1.property).2
  intro heq
  rw [heq] at htree
  exact Bool.false_ne_true (hport.symm.trans htree)

/-- Depth together with the chosen contour dart identifies every vertex of
the padded component. -/
theorem componentCanonicalPaddedDart_depth_injective
    {u v : NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)}
    (hd : componentPaddedDepth g hg base u =
      componentPaddedDepth g hg base v)
    (ha : componentCanonicalPaddedDart g hg base (decideAligned g).2 u =
      componentCanonicalPaddedDart g hg base (decideAligned g).2 v) :
    u = v := by
  cases u with
  | inl p =>
      cases v with
      | inl q =>
          exact congrArg Sum.inl (Subtype.ext ha)
      | inr v =>
          cases v with
          | inl w =>
              have hw := componentTreeDepth_lt_vertices g base w
              change g.vertices = componentTreeDepth g base w at hd
              omega
          | inr pk =>
              have hk := pk.property.2
              change g.vertices = pk.val.2 at hd
              omega
  | inr u =>
      cases u with
      | inl w =>
          cases v with
          | inl p =>
              have hw := componentTreeDepth_lt_vertices g base w
              change componentTreeDepth g base w = g.vertices at hd
              omega
          | inr v =>
              cases v with
              | inl z =>
                  have hanchor :
                      componentVertexAnchor g hg base (decideAligned g).2 w =
                        componentVertexAnchor g hg base (decideAligned g).2 z := ha
                  exact congrArg (fun x => Sum.inr (Sum.inl x))
                    (componentVertexAnchor_injective g hg base
                      (decideAligned g).2 hanchor)
              | inr pk =>
                  have hdepth : componentTreeDepth g base w = pk.val.2 := hd
                  exact False.elim
                    (componentVertexAnchor_ne_legPort g hg base w pk
                      hdepth ha)
      | inr pk =>
          cases v with
          | inl p =>
              have hk := pk.property.2
              change pk.val.2 = g.vertices at hd
              omega
          | inr v =>
              cases v with
              | inl w =>
                  have hdepth : componentTreeDepth g base w = pk.val.2 :=
                    hd.symm
                  exact False.elim
                    (componentVertexAnchor_ne_legPort g hg base w pk
                      hdepth ha.symm)
              | inr qk =>
                  have hport : pk.val.1 = qk.val.1 := Subtype.ext ha
                  have hk : pk.val.2 = qk.val.2 := hd
                  have hpq : pk = qk :=
                    Subtype.ext (Prod.ext hport hk)
                  exact congrArg (fun x => Sum.inr (Sum.inr x)) hpq

/-- The canonical full-contour heights separate distinct vertices on each
integer depth line. -/
theorem componentCanonicalPaddedHeight_point_injective
    {u v : NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)}
    (hd : componentPaddedDepth g hg base u =
      componentPaddedDepth g hg base v)
    (hh : componentCanonicalPaddedHeight g hg base
        (decideAligned g).2 u =
      componentCanonicalPaddedHeight g hg base
        (decideAligned g).2 v) : u = v := by
  rw [componentCanonicalPaddedHeight_eq_fullHeight,
    componentCanonicalPaddedHeight_eq_fullHeight] at hh
  have hu := componentCanonicalPaddedDart_mem_fullWord g hg base u
  have hv := componentCanonicalPaddedDart_mem_fullWord g hg base v
  have ha := componentFullHeight_eq_of_mem g hg (decideAligned g).2 base
    hu hv hh
  exact componentCanonicalPaddedDart_depth_injective g hg base hd ha

/-- The remaining edge-order condition for the concrete full-contour rank
placement. It compares the source and destination ranks of two padded edges
in the same depth strip. -/
def ComponentCanonicalPaddedEdgeOrder : Prop :=
  ∀ e f : componentTreeEdge g base ⊕
      MultiGraph.paddedLegEdge
        (componentPortHost g hg base)
        (componentTreeDepth g base) g.vertices,
    e ≠ f →
    componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src e) =
      componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src f) →
    (componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src e) ≤
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src f) ∧
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst e) <
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst f)) ∨
    (componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src f) ≤
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src e) ∧
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst f) <
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst e))

/-- The nontrivial part of the edge order: between distinct sources in one
depth strip, the full-contour rank order must persist at their destinations. -/
def ComponentCanonicalPaddedStrictSourceOrder : Prop :=
  ∀ e f : componentTreeEdge g base ⊕
      MultiGraph.paddedLegEdge
        (componentPortHost g hg base)
        (componentTreeDepth g base) g.vertices,
    componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src e) =
      componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src f) →
    (componentPaddedTree g hg base).src e ≠
      (componentPaddedTree g hg base).src f →
    componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src e) <
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).src f) →
    componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst e) <
      componentCanonicalPaddedHeight g hg base (decideAligned g).2
        ((componentPaddedTree g hg base).dst f)

/-- Destination uniqueness handles common-source fans. Only the strict
distinct-source comparison remains to be supplied. -/
theorem componentCanonicalPaddedEdgeOrder_of_strictSource
    (hstrict : ComponentCanonicalPaddedStrictSourceOrder g hg base) :
    ComponentCanonicalPaddedEdgeOrder g hg base := by
  exact MultiGraph.PlaneDrawing.layeredOrder_of_strictSource
    (componentPaddedTree g hg base)
    (componentPaddedDepth g hg base)
    (componentCanonicalPaddedHeight g hg base (decideAligned g).2)
    (MultiGraph.paddedTreePorts_step
      (componentSelectedTree g hg base)
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices
      (componentSelectedTree_step g hg base))
    (by intro u v hd hh
        exact componentCanonicalPaddedHeight_point_injective g hg base hd hh)
    (componentPaddedTree_dst_injective g hg base)
    hstrict

/-- The concrete rank placement turns the remaining edge-order condition
into a literal plane drawing of the actual selected component and matching. -/
def nonTreeMatchingCanonicalPaddedDrawing
    (haccept : (decideAligned g).1 = true)
    (horder : ComponentCanonicalPaddedEdgeOrder g hg base) :
    MultiGraph.PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)) := by
  exact nonTreeMatchingFullHeightWithComponentPaddedDrawing g hg base
    haccept (componentCanonicalPaddedHeight g hg base (decideAligned g).2)
    (by intro u v hd hh
        exact componentCanonicalPaddedHeight_point_injective g hg base hd hh)
    horder (by intro p; rfl)

/-- A strict order comparison only for distinct sources yields the same
literal plane drawing. -/
def nonTreeMatchingCanonicalPaddedDrawing_of_strictSource
    (haccept : (decideAligned g).1 = true)
    (hstrict : ComponentCanonicalPaddedStrictSourceOrder g hg base) :
    MultiGraph.PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)) :=
  nonTreeMatchingCanonicalPaddedDrawing g hg base haccept
    (componentCanonicalPaddedEdgeOrder_of_strictSource g hg base hstrict)

end PlanarHom.PlanarityLRRealization
