module

public import SymPlGH.Statement.PlaneGraphSubdivision

/-!
# Subdividing selected edges of a plane multigraph

Each selected edge occurrence receives one midpoint and two half-edge
occurrences. Unselected edges retain their original endpoints and curves.
The construction works with loops, parallel edges and isolated vertices.
-/

@[expose] public section

namespace PlanarCounting.Statement

open unitInterval

noncomputable section

/-- Original edge occurrences that remain intact. -/
abbrev UnselectedEdge {E : Type} (selected : E → Bool) :=
  {e : E // selected e = false}

/-- Edge occurrences that receive a midpoint. -/
abbrev SelectedEdge {E : Type} (selected : E → Bool) :=
  {e : E // selected e = true}

/-- Subdivide precisely the selected edge occurrences. -/
def MultiGraph.subdivideSelected {V E : Type}
    (G : MultiGraph V E) (selected : E → Bool) :
    MultiGraph (V ⊕ SelectedEdge selected)
      (UnselectedEdge selected ⊕ (SelectedEdge selected × Bool)) where
  src
    | .inl e => .inl (G.src e)
    | .inr (e, side) => if side then .inr e else .inl (G.src e)
  dst
    | .inl e => .inl (G.dst e)
    | .inr (e, side) => if side then .inl (G.dst e) else .inr e

/-- Reuse each old curve, restricting only selected curves to their
two half-intervals. -/
def PlaneDrawing.subdivideSelected {V E : Type}
    {G : MultiGraph V E} (drawing : PlaneDrawing G)
    (selected : E → Bool) : PlaneDrawing (G.subdivideSelected selected) where
  point := Sum.elim drawing.point
    (fun edge => drawing.curve edge.1 half)
  point_injective := by
    intro first second h
    cases first with
    | inl first =>
      cases second with
      | inl second =>
          exact congrArg Sum.inl (drawing.point_injective h)
      | inr second =>
          exact False.elim
            (drawing.interior_avoids second.1 half half_inside first h.symm)
    | inr first =>
      cases second with
      | inl second =>
          exact False.elim
            (drawing.interior_avoids first.1 half half_inside second h)
      | inr second =>
          have heq := (drawing.interior_injective first.1 second.1
            half half half_inside half_inside h).1
          exact congrArg Sum.inr (Subtype.ext heq)
  curve
    | .inl edge => drawing.curve edge.1
    | .inr (edge, side) =>
        (drawing.curve edge.1).comp (halfParameter side)
  curve_zero := by
    intro edge
    cases edge with
    | inl edge => simp [MultiGraph.subdivideSelected, drawing.curve_zero]
    | inr pair =>
        rcases pair with ⟨edge, side⟩
        cases side <;>
          simp [MultiGraph.subdivideSelected, drawing.curve_zero]
  curve_one := by
    intro edge
    cases edge with
    | inl edge => simp [MultiGraph.subdivideSelected, drawing.curve_one]
    | inr pair =>
        rcases pair with ⟨edge, side⟩
        cases side <;>
          simp [MultiGraph.subdivideSelected, drawing.curve_one]
  interior_injective := by
    intro first second s t hs ht h
    cases first with
    | inl first =>
      cases second with
      | inl second =>
          obtain ⟨he, hst⟩ := drawing.interior_injective
            first.1 second.1 s t hs ht h
          exact ⟨congrArg Sum.inl (Subtype.ext he), hst⟩
      | inr pair =>
          rcases pair with ⟨second, side⟩
          have he := (drawing.interior_injective first.1 second.1
            s _ hs (halfParameter_inside side ht) h).1
          have hcontra : selected first.1 = selected second.1 :=
            congrArg selected he
          simp [first.2, second.2] at hcontra
    | inr pair =>
      rcases pair with ⟨first, firstSide⟩
      cases second with
      | inl second =>
          have he := (drawing.interior_injective first.1 second.1
            _ t (halfParameter_inside firstSide hs) ht h).1
          have hcontra : selected first.1 = selected second.1 :=
            congrArg selected he
          simp [first.2, second.2] at hcontra
      | inr pair =>
          rcases pair with ⟨second, secondSide⟩
          obtain ⟨he, hp⟩ := drawing.interior_injective
            first.1 second.1 _ _
            (halfParameter_inside firstSide hs)
            (halfParameter_inside secondSide ht) h
          obtain ⟨hside, hst⟩ :=
            halfParameter_injective hs ht hp
          exact ⟨congrArg Sum.inr
            (Prod.ext (Subtype.ext he) hside), hst⟩
  interior_avoids := by
    intro edge t ht vertex h
    cases edge with
    | inl edge =>
      cases vertex with
      | inl vertex =>
          exact drawing.interior_avoids edge.1 t ht vertex h
      | inr midpoint =>
          have he := (drawing.interior_injective edge.1 midpoint.1
            t half ht half_inside h).1
          have hcontra : selected edge.1 = selected midpoint.1 :=
            congrArg selected he
          simp [edge.2, midpoint.2] at hcontra
    | inr pair =>
      rcases pair with ⟨edge, side⟩
      cases vertex with
      | inl vertex =>
          exact drawing.interior_avoids edge.1 _
            (halfParameter_inside side ht) vertex h
      | inr midpoint =>
          have hp := (drawing.interior_injective edge.1 midpoint.1
            _ half (halfParameter_inside side ht) half_inside h).2
          exact halfParameter_ne_half side ht hp

/-- Subdivision of any selected set preserves a plane drawing. -/
theorem MultiGraph.IsPlane.subdivideSelected {V E : Type}
    {G : MultiGraph V E} (hplane : G.IsPlane)
    (selected : E → Bool) :
    (G.subdivideSelected selected).IsPlane := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.subdivideSelected selected⟩

end

end PlanarCounting.Statement
