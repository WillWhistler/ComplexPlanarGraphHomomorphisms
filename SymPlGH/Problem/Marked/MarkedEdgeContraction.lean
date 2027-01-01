module

public import SymPlGH.Problem.EqualityOccurrence
public import PlanarHom.PlanarEdgeContractionExistence
public import PlanarHom.PlanarTransport
public import Mathlib.Data.Fintype.Sum

/-!
# Keeping a marked boundary occurrence during contraction
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E : Type}

private def contractedMarkedEdges (e : E) :
    {f : E ⊕ Unit // f ≠ Sum.inl e} ≃ ({f : E // f ≠ e} ⊕ Unit) where
  toFun f := match witness : f.val with
    | .inl g => .inl ⟨g,fun h => f.property (witness.trans (congrArg Sum.inl h))⟩
    | .inr j => .inr j
  invFun
    | .inl f => ⟨.inl f.val, fun h => f.property (Sum.inl.inj h)⟩
    | .inr j => ⟨.inr j, Sum.inr_ne_inl⟩
  left_inv := by
    rintro ⟨f,hf⟩
    cases f <;> rfl
  right_inv := by
    rintro (f | j) <;> rfl

private def markedContractionIncidence (G : MultiGraph V E) (u v : V)
    (e : E) (hne : G.src e ≠ G.dst e) :
    IncidenceEquiv ((G.withEdge u v).contractEdge (.inl e) hne)
      ((G.contractEdge e hne).withEdge (G.contractVertex e hne u) (G.contractVertex e hne v)) where
  vertex := Equiv.refl _
  edge := contractedMarkedEdges e
  src_eq := by
    rintro ⟨f,_⟩
    cases f <;> rfl
  dst_eq := by
    rintro ⟨f,_⟩
    cases f <;> rfl

/-- If the added boundary occurrence is kept, it still joins the
images of the chosen vertices after contracting a different edge. -/
theorem withEdge_planar_contract [Finite V] [Fintype E]
    (G : MultiGraph V E) (u v : V) (e : E) (hne : G.src e ≠ G.dst e)
    (planar : (G.withEdge u v).Planar) :
    ((G.contractEdge e hne).withEdge (G.contractVertex e hne u)
      (G.contractVertex e hne v)).Planar :=
  (markedContractionIncidence G u v e hne).planar_iff.mp (planar.contractEdge (.inl e) hne)

/-- Deleting another occurrence keeps the marked boundary edge
and its two endpoint vertices. -/
theorem withEdge_planar_erase (G : MultiGraph V E) (u v : V) (e : E)
    (planar : (G.withEdge u v).Planar) : ((eraseOccurrence G e).withEdge u v).Planar := by
  obtain ⟨D⟩ := planar
  let includeEdge : ({f : E // f ≠ e} ⊕ Unit) → E ⊕ Unit := Sum.map Subtype.val id
  have injective : Function.Injective includeEdge := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Sum.inr.inj h)
  refine ⟨{
    point := D.point
    point_injective := D.point_injective
    curve := D.curve ∘ includeEdge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }⟩
  · rintro (a|a) <;> exact D.curve_zero (includeEdge _)
  · rintro (a|a) <;> exact D.curve_one (includeEdge _)
  · intro a b s t hs ht eq
    obtain ⟨same,hts⟩ := D.interior_injective _ _ s t hs ht eq
    exact ⟨injective same,hts⟩
  · exact fun e t ht v => D.interior_avoids (includeEdge e) t ht v

end SymPlGH
