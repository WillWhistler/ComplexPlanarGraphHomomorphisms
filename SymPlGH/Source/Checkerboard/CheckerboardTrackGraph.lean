module

public import SymPlGH.Source.Checkerboard.CheckerboardSourceEdgeNames
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Physical tracks of the original checkerboard map

A half-edge joins its original vertex to the midpoint of its original
physical edge. An edge-side joins the same midpoint to its original
face centre. Both kinds of tracks keep their original dart address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom

variable (code : MapCode)

/-- Original vertex orbits, physical edge midpoints, and original face
orbits have separate points in the track graph. -/
abbrev CheckerboardTrackPoint (well : code.WellFormed) :=
  OrbitQuotient (code.rotationPermutation well) ⊕
    (code.CanonicalEdgeDart ⊕ OrbitQuotient (code.rotationPermutation well * code.pairingPermutation well))

/-- Each original dart names one half-edge and one edge-side. -/
abbrev CheckerboardTrack :=
  Fin code.dartCount ⊕ Fin code.dartCount

/-- The track point of the vertex of a dart. -/
abbrev checkerboardVertexPoint (well : code.WellFormed) (d : Fin code.dartCount) :
    code.CheckerboardTrackPoint well :=
  .inl ⟦d⟧

/-- The track point at the midpoint of the edge of a dart. -/
abbrev checkerboardMidpoint (well : code.WellFormed) (d : Fin code.dartCount) :
    code.CheckerboardTrackPoint well :=
  .inr (.inl (code.checkerboardEdgeName well d))

/-- The track point of the face of a dart. -/
abbrev checkerboardFacePoint (well : code.WellFormed) (d : Fin code.dartCount) :
    code.CheckerboardTrackPoint well :=
  .inr (.inr ⟦d⟧)

/-- The tracks on the actual original vertex, edge and face incidence
classes. Separate original occurrences give separate track edges. -/
def checkerboardTrackGraph (well : code.WellFormed) :
    MultiGraph (code.CheckerboardTrackPoint well) code.CheckerboardTrack where
  src
    | .inl d => code.checkerboardVertexPoint well d
    | .inr d => code.checkerboardMidpoint well d
  dst
    | .inl d => code.checkerboardMidpoint well d
    | .inr d => code.checkerboardFacePoint well d

/-- Both tracks named by one flag use the same physical edge. -/
def checkerboardTrackEdgeName (well : code.WellFormed) :
    code.CheckerboardTrack → code.CanonicalEdgeDart
  | .inl d | .inr d => code.checkerboardEdgeName well d

/-- A dart and its mate have the same midpoint. -/
theorem checkerboardMidpoint_mate (well : code.WellFormed) (d : Fin code.dartCount) :
    code.checkerboardMidpoint well (code.pairing d) = code.checkerboardMidpoint well d :=
  congrArg (fun e => Sum.inr (Sum.inl e)) (code.checkerboardEdgeName_mate well d)

/-- Two darts have the same edge name exactly when they lie on the same edge. -/
theorem checkerboardEdgeName_eq_iff_samePhysicalEdge (well : code.WellFormed)
    (d e : Fin code.dartCount) :
    code.checkerboardEdgeName well d = code.checkerboardEdgeName well e ↔ code.SamePhysicalEdge d e := by
  have read (a : Fin code.dartCount) :
      code.SamePhysicalEdge (code.checkerboardEdgeName well a).val a := by
    change min a (code.pairing a) = a ∨ min a (code.pairing a) = code.pairing a
    rcases le_total a (code.pairing a) with ordered | ordered
    · exact Or.inl (min_eq_left ordered)
    · exact Or.inr (min_eq_right ordered)
  constructor
  · intro equal
    have de := read d
    rw [equal] at de
    exact code.samePhysicalEdge_trans well (code.samePhysicalEdge_symm well de) (read e)
  · rintro (rfl | rfl)
    · rfl
    · exact code.checkerboardEdgeName_mate well e

end SymPlGH.Source.MapCode
