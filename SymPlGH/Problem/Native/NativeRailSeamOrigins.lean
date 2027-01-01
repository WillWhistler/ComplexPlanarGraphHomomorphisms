module

public import SymPlGH.Problem.Native.NativeDirectRailJoinRead
public import SymPlGH.Problem.Marked.MarkedSeamWordOrigins

/-!
# Original marked vertices of the native two-piece seam

The same origin options index the physical interval join and
the separately named native rail roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev NativeRailSeamOrigins.A := directRailSeam G H matched
open NativeRailSeamOrigins
abbrev E_nativeRailSeamOrigins := directRailSeamIncidence G H matched

/-- The original left vertex of a seam vertex, if any. -/
def directRailSeamLeftOrigin (x : (A G H matched).Vertex) : Option G.OldVertex :=
  (seamLeftOrigin ((E_nativeRailSeamOrigins G H matched).vertex x)).map G.seamPieceNumber

/-- The original right vertex of a seam vertex, if any. -/
def directRailSeamRightOrigin (x : (A G H matched).Vertex) : Option H.OldVertex :=
  (seamRightOrigin ((E_nativeRailSeamOrigins G H matched).vertex x)).map H.seamPieceNumber

private theorem map_eq_some {I J : Type} (f : I ≃ J) (xs : Option I) (p : I) :
    xs.map f = some (f p) ↔ xs = some p := by
  cases xs <;> simp

/-- A seam vertex has left origin `v` exactly when it is the image of the old vertex `v` of the
    left gadget. -/
theorem directRailSeam_leftOrigin_eq_some
    (x : (A G H matched).Vertex) (v : G.OldVertex) :
    directRailSeamLeftOrigin G H matched x = some v ↔ (A G H matched).vertex false v = x := by
  obtain ⟨p,rfl⟩ := G.seamPieceNumber.surjective v
  unfold directRailSeamLeftOrigin
  rw [map_eq_some G.seamPieceNumber,seamLeftOrigin_eq_some,
    ← directRailSeam_incidence_left G H matched p,(E_nativeRailSeamOrigins G H matched).vertex.injective.eq_iff]

/-- A seam vertex has right origin `v` exactly when it is the image of the old vertex `v` of the
    right gadget. -/
theorem directRailSeam_rightOrigin_eq_some
    (x : (A G H matched).Vertex) (v : H.OldVertex) :
    directRailSeamRightOrigin G H matched x = some v ↔ (A G H matched).vertex true v = x := by
  obtain ⟨p,rfl⟩ := H.seamPieceNumber.surjective v
  unfold directRailSeamRightOrigin
  rw [map_eq_some H.seamPieceNumber,seamRightOrigin_eq_some,
    ← directRailSeam_incidence_right G H matched p,(E_nativeRailSeamOrigins G H matched).vertex.injective.eq_iff]

/-- The join numbering preserves the shore side of seam vertices. -/
theorem directRailSeam_joinNumbering_shore (law : G.MarkedSeamLaw H)
    (x : (A G H matched).Vertex) :
    shoreSide ((directRailSeamJoinNumbering G H matched law).vertex x) = (A G H matched).vertexSide x := by
  let O := G.markedSeamOccurrence H matched
  change shoreSide (O.vertexNumber ((E_nativeRailSeamOrigins G H matched).vertex x)) = _
  rw [O.vertexNumber_side]
  rcases x with (i | j) | ⟨(_|_),v⟩
  · exact G.markedSeamPorts_typed H i
  · change G.seamPieceSide (.inr (.inl j)) = u (Fin.natAdd a j)
    unfold ResidueBoundaryGadget.seamPieceSide
    rw [G.seamPieceNumber_shared]
    exact G.typed _
  · change G.seamPieceSide (.inr (.inr v)) = shoreSide v.val
    unfold ResidueBoundaryGadget.seamPieceSide
    exact congrArg shoreSide (G.seamPieceNumber_private (v : G.PrivateVertex))
  · change H.seamPieceSide (.inr (.inr v)) = shoreSide v.val
    unfold ResidueBoundaryGadget.seamPieceSide
    exact congrArg shoreSide (H.seamPieceNumber_private (v : H.PrivateVertex))

end SymPlGH.TwoSorted.NativeSeamGraph
