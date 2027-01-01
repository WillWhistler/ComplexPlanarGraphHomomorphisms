module

public import SymPlGH.Problem.Marked.MarkedEdgeContraction
public import PlanarHom.PlanarGadgetInsertion

/-!
# Reading a marked boundary pair

A surviving marked edge certifies cofaciality. If its endpoints
coincide, reserve the midpoint of its curve for a new isolated
vertex. A half of the marked curve then certifies a pair of
distinct cofacial vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval

variable {V E : Type}

/-- One extra isolated vertex gives a second exposed terminal. -/
def addIsolatedVertex (G : MultiGraph V E) : MultiGraph (V ⊕ Unit) E where
  src e := .inl (G.src e)
  dst e := .inl (G.dst e)

/-- The first half of the physical marker supplies a cofacial pair
with a new isolated vertex when the original pin positions merge. -/
theorem withEdge_planar_addIsolatedVertex (G : MultiGraph V E) (u v : V)
    (plane : (G.withEdge u v).Planar) :
    ((addIsolatedVertex G).withEdge (.inl u) (.inr ())).Planar := by
  obtain ⟨D⟩ := plane
  let marker : E ⊕ Unit := .inr ()
  let pt := Sum.elim D.point (fun _ : Unit => D.curve marker PlaneDrawing.half)
  let curve := Sum.elim (fun e : E => D.curve (.inl e))
    (fun _ : Unit => (D.curve marker).comp (PlaneDrawing.halfParameter false))
  refine ⟨{
    point := pt
    point_injective := ?_
    curve := curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }⟩
  · rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (D.point_injective eq)
    · exact (D.interior_avoids marker _ PlaneDrawing.half_inside a eq.symm).elim
    · exact (D.interior_avoids marker _ PlaneDrawing.half_inside b eq).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (e|⟨⟩)
    · exact D.curve_zero (.inl e)
    · change D.curve marker (PlaneDrawing.halfParameter false 0) = D.point u
      rw [PlaneDrawing.halfParameter_false_zero]
      exact D.curve_zero marker
  · rintro (e|⟨⟩)
    · exact D.curve_one (.inl e)
    · change D.curve marker (PlaneDrawing.halfParameter false 1) = D.curve marker PlaneDrawing.half
      rw [PlaneDrawing.halfParameter_false_one]
  · rintro (e|⟨⟩) (f|⟨⟩) s t hs ht eq
    · obtain ⟨h1,h2⟩ := D.interior_injective (.inl e) (.inl f) s t hs ht eq
      exact ⟨h1,h2⟩
    · have h := (D.interior_injective (.inl e) marker _ _ hs
        (PlaneDrawing.halfParameter_inside false ht) eq).1
      exact (Sum.inl_ne_inr h).elim
    · have h := (D.interior_injective marker (.inl f) _ _
        (PlaneDrawing.halfParameter_inside false hs) ht eq).1
      exact (Sum.inr_ne_inl h).elim
    · have h := (D.interior_injective marker marker _ _
        (PlaneDrawing.halfParameter_inside false hs)
        (PlaneDrawing.halfParameter_inside false ht) eq).2
      exact ⟨rfl,(PlaneDrawing.halfParameter_injective hs ht h).2⟩
  · rintro (e|⟨⟩) t inside (w|⟨⟩) eq
    · exact D.interior_avoids (.inl e) t inside w eq
    · have h := (D.interior_injective (.inl e) marker _ _ inside PlaneDrawing.half_inside eq).1
      exact Sum.inl_ne_inr h
    · exact D.interior_avoids marker _ (PlaneDrawing.halfParameter_inside false inside) w eq
    · have h := (D.interior_injective marker marker _ _
        (PlaneDrawing.halfParameter_inside false inside) PlaneDrawing.half_inside eq).2
      exact PlaneDrawing.halfParameter_ne_half false inside h

/-- An added terminal edge gives an outer-cofacial representative
of the original two-terminal graph. -/
theorem planarEdgeGadget_of_withEdge_planar [Finite V] [Finite E] (G : TwoTerminal V E)
    (plane : (G.withEdge (.inl false) (.inl true)).Planar) : PlanarEdgeGadget G := by
  have distinct : (Sum.inl false : Bool ⊕ V) ≠ .inl true := by simp
  obtain ⟨d,face⟩ := (exists_cofacialDrawing_iff_withEdge_planar _ _ distinct).mpr plane
  obtain ⟨D,segment⟩ := face.exists_straightTerminalDrawing distinct
  obtain ⟨N,slit,left,right⟩ := D.exists_normalizedSlitDrawing distinct segment
  exact (stripDrawingOfSlit N slit left right).planarEdgeGadget

end SymPlGH
