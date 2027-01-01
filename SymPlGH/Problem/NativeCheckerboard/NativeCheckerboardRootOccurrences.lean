module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRootPlacement
public import PlanarHom.FisherIncidenceOrdering

/-!
# Retain the marked root and body occurrences

The root and shorter pieces keep every edge independently.
The old shore of each joined vertex is unchanged by its address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    {n : ℕ} (C : BodyIncidenceChart D n)

local notation "out" => checkerboardSiteArity n

abbrev G_nativeCheckerboardRootOccurrences := rootAtom D n
abbrev NativeCheckerboardRootOccurrences.H := turnedBody D n
open NativeCheckerboardRootOccurrences
abbrev A_nativeCheckerboardRootOccurrences := siteNative D n

/-- The edges of the root seam are the edges of the site. -/
def placedRootEdges : (G_nativeCheckerboardRootOccurrences D (n := n)).OldEdge ⊕ (H D (n := n)).OldEdge ≃ (A_nativeCheckerboardRootOccurrences D (n := n)).Edge :=
  ((Equiv.refl _).sumCongr (turnedBodyChart D C).incidence.edge).trans (rootedEdges D n)

private theorem rootEdge_left (e : (G_nativeCheckerboardRootOccurrences D (n := n)).OldEdge) :
    placedRootEdges D C (.inl e) = ⟨rootCoupon n,(rootCopy D n).incidence.edge e⟩ := rfl

private theorem rootEdge_right (e : (H D (n := n)).OldEdge) :
    placedRootEdges D C (.inr e) =
      ⟨.inr ((turnedBodyChart D C).incidence.edge e).1,((turnedBodyChart D C).incidence.edge e).2⟩ := by
  change rootedEdges D n (.inr ((turnedBodyChart D C).incidence.edge e)) = _
  rcases read : (turnedBodyChart D C).incidence.edge e with ⟨c,v⟩
  rfl

private theorem rootEdgeLeft_dart (e : (G_nativeCheckerboardRootOccurrences D (n := n)).OldEdge) (right : Bool) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).graph.dartVertex (placedRootEdges D C (.inl e),right) =
      (placedRoot D C).left (((G_nativeCheckerboardRootOccurrences D (n := n)).seamPiece (a := 1) (b := 2)).dartVertex (e,right)) := by
  rw [rootEdge_left]
  cases right
  · change (A_nativeCheckerboardRootOccurrences D (n := n)).vertex (rootCoupon n)
        (((A_nativeCheckerboardRootOccurrences D (n := n)).localGraph (rootCoupon n)).src ((rootCopy D n).incidence.edge e)) =
      rootAddress D n (((G_nativeCheckerboardRootOccurrences D (n := n)).seamPiece (a := 1) (b := 2)).src e)
    rw [rootAddress_local]
    exact congrArg ((A_nativeCheckerboardRootOccurrences D (n := n)).vertex (rootCoupon n))
      (((rootCopy D n).incidence.src_eq e).trans
        (congrArg (rootCopy D n).incidence.vertex (((G_nativeCheckerboardRootOccurrences D (n := n)).seamPieceIncidence (a := 1) (b := 2)).src_eq e)))
  · change (A_nativeCheckerboardRootOccurrences D (n := n)).vertex (rootCoupon n)
        (((A_nativeCheckerboardRootOccurrences D (n := n)).localGraph (rootCoupon n)).dst ((rootCopy D n).incidence.edge e)) =
      rootAddress D n (((G_nativeCheckerboardRootOccurrences D (n := n)).seamPiece (a := 1) (b := 2)).dst e)
    rw [rootAddress_local]
    exact congrArg ((A_nativeCheckerboardRootOccurrences D (n := n)).vertex (rootCoupon n))
      (((rootCopy D n).incidence.dst_eq e).trans
        (congrArg (rootCopy D n).incidence.vertex (((G_nativeCheckerboardRootOccurrences D (n := n)).seamPieceIncidence (a := 1) (b := 2)).dst_eq e)))

private theorem rootedBody_dart (e : (bodyNative D n).Edge) (right : Bool) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).graph.dartVertex (⟨.inr e.1,e.2⟩,right) =
      rootedBodyAddress D n ((bodyGraph D n).dartVertex (e,right)) := by
  rcases e with ⟨c,e⟩
  cases right
  · exact (rootedBodyAddress_local D n c (((bodyNative D n).localGraph c).src e)).symm
  · exact (rootedBodyAddress_local D n c (((bodyNative D n).localGraph c).dst e)).symm

private theorem rootEdgeRight_dart (e : (H D (n := n)).OldEdge) (right : Bool) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).graph.dartVertex (placedRootEdges D C (.inr e),right) =
      (placedRoot D C).right (((H D (n := n)).seamPiece (a := out) (b := 2)).dartVertex (e,right)) := by
  rw [rootEdge_right,rootedBody_dart]
  cases right
  · change rootedBodyAddress D n ((bodyGraph D n).src ((turnedBodyChart D C).incidence.edge e)) =
      rootedBodyAddress D n ((turnedBodyChart D C).incidence.vertex
        ((H D (n := n)).seamPieceNumber (((H D (n := n)).seamPiece (a := out) (b := 2)).src e)))
    exact congrArg (rootedBodyAddress D n)
      (((turnedBodyChart D C).incidence.src_eq e).trans
        (congrArg (turnedBodyChart D C).incidence.vertex (((H D (n := n)).seamPieceIncidence (a := out) (b := 2)).src_eq e)))
  · change rootedBodyAddress D n ((bodyGraph D n).dst ((turnedBodyChart D C).incidence.edge e)) =
      rootedBodyAddress D n ((turnedBodyChart D C).incidence.vertex
        ((H D (n := n)).seamPieceNumber (((H D (n := n)).seamPiece (a := out) (b := 2)).dst e)))
    exact congrArg (rootedBodyAddress D n)
      (((turnedBodyChart D C).incidence.dst_eq e).trans
        (congrArg (turnedBodyChart D C).incidence.vertex (((H D (n := n)).seamPieceIncidence (a := out) (b := 2)).dst_eq e)))

/-- A placed root edge starts at the placed image of the source of the corresponding seam piece
    edge of the root or the turned body. -/
theorem placedRootEdges_src (e : (G_nativeCheckerboardRootOccurrences D (n := n)).OldEdge ⊕ (H D (n := n)).OldEdge) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).graph.src (placedRootEdges D C e) =
      e.elim ((placedRoot D C).left ∘ ((G_nativeCheckerboardRootOccurrences D (n := n)).seamPiece (a := 1) (b := 2)).src)
        ((placedRoot D C).right ∘ ((H D (n := n)).seamPiece (a := out) (b := 2)).src) := by
  cases e with
  | inl e => exact rootEdgeLeft_dart D C e false
  | inr e => exact rootEdgeRight_dart D C e false

/-- A placed root edge ends at the placed image of the target of the corresponding seam piece edge
    of the root or the turned body. -/
theorem placedRootEdges_dst (e : (G_nativeCheckerboardRootOccurrences D (n := n)).OldEdge ⊕ (H D (n := n)).OldEdge) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).graph.dst (placedRootEdges D C e) =
      e.elim ((placedRoot D C).left ∘ ((G_nativeCheckerboardRootOccurrences D (n := n)).seamPiece (a := 1) (b := 2)).dst)
        ((placedRoot D C).right ∘ ((H D (n := n)).seamPiece (a := out) (b := 2)).dst) := by
  cases e with
  | inl e => exact rootEdgeLeft_dart D C e true
  | inr e => exact rootEdgeRight_dart D C e true

/-- A root vertex keeps its seam piece side after placement. -/
theorem placedRoot_tag_left (v : RootVertex D n) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).vertexSide ((placedRoot D C).left v) =
      (G_nativeCheckerboardRootOccurrences D (n := n)).seamPieceSide (a := 1) (b := 2) v := by
  change (A_nativeCheckerboardRootOccurrences D (n := n)).vertexSide (rootAddress D n v) = _
  rw [rootAddress_local,NativeSeamGraph.vertex_side]
  exact (rootCopy D n).shore ((G_nativeCheckerboardRootOccurrences D (n := n)).seamPieceNumber v)

private theorem rootedBodyAddress_tag (v : BodyVertex D n) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).vertexSide (rootedBodyAddress D n v) = bodyTag D n v := by
  cases v <;> rfl

/-- A turned body vertex keeps its seam piece side after placement. -/
theorem placedRoot_tag_right (v : TurnedBodyVertex D n) :
    (A_nativeCheckerboardRootOccurrences D (n := n)).vertexSide ((placedRoot D C).right v) =
      (H D (n := n)).seamPieceSide (a := out) (b := 2) v := by
  change (A_nativeCheckerboardRootOccurrences D (n := n)).vertexSide
    (rootedBodyAddress D n ((turnedBodyChart D C).incidence.vertex ((H D (n := n)).seamPieceNumber v))) = _
  rw [rootedBodyAddress_tag]
  exact (turnedBodyChart D C).tag ((H D (n := n)).seamPieceNumber v)

end SymPlGH.Record.CheckerboardSiteCoupon
