module

public import SymPlGH.Problem.Swept.SweptRegionCapPlacement
public import SymPlGH.Problem.Swept.SweptNumberedCutPorts
public import SymPlGH.Problem.Numbered.NumberedBodyCapTrace
public import SymPlGH.Problem.Numbered.NumberedBodyRotationRead

/-!
# The paid caps of the actual numbered swept component

A residual half-edge uses the paid flag of its whole piece and
the half selector. The exterior port carries its paid rim flag.
The cap writer preserves exactly the exterior word of the contour.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open Kasteleyn SymPlGH

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {root : V ⊕ E} (P : D.SweptRegionCapPlacement W root)

/-- The cap program closes this contour and returns its measured
exterior word in the same numbering. -/
def ReadsPaidCaps (edgeNumber : E × Bool ↪ ℕ)
    (portNumber : (Dart (E × Bool) ⊕ D.SweptCutPort W) ↪ ℕ) : Prop :=
  let listed := P.contour.remaining.toList.map edgeNumber
  let result := numberedBodyResidualRoster (listed,P.contour.ports.map portNumber)
  result.1 = P.contour.exteriorPorts.map portNumber ∧
    NumberedBodyCapTrace P.contour result.2 ∧ result.2.length = P.contour.remaining.card

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing BodyContour
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E)

local notation "CutPort" => PlaneDrawing.SweptCutPort
  (OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D) W
local notation "width" => code.dartCount+2*Nat.card M.cuts.Cut

/-- The two halves of an actual cut piece use its original
forward table flag and their own selector bit. -/
def capEdgeNumber : (M.cuts.Piece × Bool) ↪ ℕ where
  toFun e := 2*(M.cutDartNumber align edges (e.1,true)).val+e.2.toNat
  inj' := by
    rintro ⟨e,r⟩ ⟨f,s⟩ same
    have er := Bool.toNat_le r
    have es := Bool.toNat_le s
    dsimp only at same
    have piece : (M.cutDartNumber align edges (e,true)).val =
        (M.cutDartNumber align edges (f,true)).val := by omega
    have directions : ((e,true) : Dart M.cuts.Piece) = (f,true) :=
      (M.cutDartNumber align edges).injective (Fin.ext piece)
    have halves : r.toNat = s.toNat := by omega
    have edge := congrArg (fun d : Dart M.cuts.Piece => d.1) directions
    exact Prod.ext edge (by cases r <;> cases s <;> simp_all)

/-- Cap edge numbers are below twice the width. -/
theorem capEdgeNumber_lt (e : M.cuts.Piece × Bool) :
    M.capEdgeNumber align edges e < 2*width := by
  have flag := (M.cutDartNumber align edges (e.1,true)).isLt
  have bit := Bool.toNat_le e.2
  change 2*(M.cutDartNumber align edges (e.1,true)).val+e.2.toNat < _
  omega

/-- The wire cap scanner distinguishes its residual edge numbers
from genuine exposed rim numbers by a fixed offset. -/
def capPortNumber : (Dart (M.cuts.Piece × Bool) ⊕ CutPort) ↪ ℕ where
  toFun := Sum.elim (bodyPortNumber (M.capEdgeNumber align edges))
    (fun p => bodyDartNumber (2*width+(M.cutPortNumber align edges p).val) true)
  inj' := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl ((bodyPortNumber (M.capEdgeNumber align edges)).injective same)
    · have read := congrArg (· / 2) same
      change bodyDartNumber (M.capEdgeNumber align edges a.1) a.2 / 2 =
        bodyDartNumber (2*width+(M.cutPortNumber align edges b).val) true / 2 at read
      rw [bodyDartNumber_edge,bodyDartNumber_edge] at read
      have small := M.capEdgeNumber_lt align edges a.1
      omega
    · have read := congrArg (· / 2) same
      change bodyDartNumber (2*width+(M.cutPortNumber align edges a).val) true / 2 =
        bodyDartNumber (M.capEdgeNumber align edges b.1) b.2 / 2 at read
      rw [bodyDartNumber_edge,bodyDartNumber_edge] at read
      have small := M.capEdgeNumber_lt align edges b.1
      omega
    · have read := congrArg (· / 2) same
      change bodyDartNumber (2*width+(M.cutPortNumber align edges a).val) true / 2 =
        bodyDartNumber (2*width+(M.cutPortNumber align edges b).val) true / 2 at read
      rw [bodyDartNumber_edge,bodyDartNumber_edge] at read
      exact congrArg Sum.inr ((M.cutPortNumber align edges).injective
        (Fin.ext (Nat.add_left_cancel read)))

/-- A residual cap port is the body dart of its cap edge. -/
@[simp] theorem capPortNumber_residual (e : M.cuts.Piece × Bool) (side : Bool) :
    M.capPortNumber align edges (.inl (e,side)) = bodyDartNumber (M.capEdgeNumber align edges e) side := rfl

/-- An exterior cap port is numbered as the forward body dart after the `2 width` interior darts. -/
@[simp] theorem capPortNumber_exterior (p : CutPort) :
    M.capPortNumber align edges (.inr p) = bodyDartNumber (2*width+(M.cutPortNumber align edges p).val) true := rfl

variable [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
