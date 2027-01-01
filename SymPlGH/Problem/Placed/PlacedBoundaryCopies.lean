module

public import PlanarHom.PlaneDrawingBoundaryGluing

/-!
# Attach disjoint placed copies at their named shared pins

An indexed family of placed copies shares only named vertices
with the old drawing. Its actual private vertices and old edge
occurrences are unchanged in the common drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

variable {V E B W F J : Type*}

/-- The vertex map of copy `i`: its boundary goes to the named shared pins and its private vertices
    to their own copies. -/
def attachCopySite (pins : J → B ↪ V) (i : J) : B ⊕ W → V ⊕ (J × W) :=
  Sum.elim (fun b => Sum.inl (pins i b)) (fun w => Sum.inr (i,w))

/-- The original edge columns are followed by one actual copy of
the attached graph at each named site. -/
def attachBoundaryCopies (G : MultiGraph V E) (H : MultiGraph (B ⊕ W) F)
    (pins : J → B ↪ V) : MultiGraph (V ⊕ (J × W)) (E ⊕ (J × F)) where
  src := Sum.elim (Sum.inl ∘ G.src) (fun q => attachCopySite pins q.1 (H.src q.2))
  dst := Sum.elim (Sum.inl ∘ G.dst) (fun q => attachCopySite pins q.1 (H.dst q.2))

namespace PlaneDrawing

variable {G : MultiGraph V E} {H : MultiGraph (B ⊕ W) F}

/-- Draw the actual glued graph. The overlap premise names which
original pins are shared, so no transport identifies private
vertices or curve interiors. -/
def attachBoundaryCopies (D : PlaneDrawing G) (C : J → PlaneDrawing H) (pins : J → B ↪ V)
    (read : ∀ i b, (C i).point (.inl b) = D.point (pins i b))
    (overlap : ∀ i, D.support ∩ (C i).support ⊆ range (D.point ∘ pins i))
    (separated : Pairwise fun i j => Disjoint (C i).support (C j).support) :
    PlaneDrawing (G.attachBoundaryCopies H pins) := by
  let point : V ⊕ (J × W) → Plane := Sum.elim D.point (fun q => (C q.1).point (.inr q.2))
  let curve : E ⊕ (J × F) → C(unitInterval,Plane) := Sum.elim D.curve (fun q => (C q.1).curve q.2)
  have attach (i : J) (v : B ⊕ W) : point (attachCopySite pins i v) = (C i).point v := by
    rcases v with b | w
    · exact (read i b).symm
    · rfl
  have siteIn (i : J) (v : B ⊕ W) : (C i).point v ∈ (C i).support := Or.inl ⟨v,rfl⟩
  have oldSite (v : V) : D.point v ∈ D.support := Or.inl ⟨v,rfl⟩
  have edgeIn (i : J) (e : F) (t : unitInterval) : (C i).curve e t ∈ (C i).support :=
    Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  have oldEdge (e : E) (t : unitInterval) : D.curve e t ∈ D.support :=
    Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  have oldInterior (e : E) (t : unitInterval) (proper : Inside t) (i : J) :
      D.curve e t ∉ (C i).support := by
    intro onCopy
    obtain ⟨b,atPin⟩ := overlap i ⟨oldEdge e t,onCopy⟩
    exact D.interior_avoids e t proper (pins i b) atPin.symm
  have copyInterior (i : J) (e : F) (t : unitInterval) (proper : Inside t) :
      (C i).curve e t ∉ D.support := by
    intro inOld
    obtain ⟨b,atPin⟩ := overlap i ⟨inOld,edgeIn i e t⟩
    exact (C i).interior_avoids e t proper (.inl b) (atPin.symm.trans (read i b).symm)
  have oldPrivate (v : V) (i : J) (w : W) : D.point v ≠ (C i).point (.inr w) := by
    intro same
    obtain ⟨b,atPin⟩ := overlap i ⟨same ▸ oldSite v,siteIn i (.inr w)⟩
    have clash : (Sum.inl b : B ⊕ W) = Sum.inr w := (C i).point_injective ((read i b).trans atPin)
    cases clash
  refine {
    point := point
    curve := curve
    point_injective := ?_
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · rintro (a | ⟨i,w⟩) (b | ⟨j,u⟩) same
    · exact congrArg Sum.inl (D.point_injective same)
    · exact (oldPrivate a j u same).elim
    · exact (oldPrivate b i w same.symm).elim
    · rcases eq_or_ne i j with rfl | other
      · exact congrArg (fun v => Sum.inr (i,v)) (Sum.inr.inj ((C i).point_injective same))
      · have equal : (C i).point (.inr w) = (C j).point (.inr u) := same
        exact (disjoint_left.mp (separated other) (siteIn i (.inr w))
          (equal.symm ▸ siteIn j (.inr u))).elim
  · rintro (e | ⟨i,e⟩)
    · exact D.curve_zero e
    · exact ((C i).curve_zero e).trans (attach i (H.src e)).symm
  · rintro (e | ⟨i,e⟩)
    · exact D.curve_one e
    · exact ((C i).curve_one e).trans (attach i (H.dst e)).symm
  · rintro (e | ⟨i,e⟩) (f | ⟨j,f⟩) s t hs ht same
    · obtain ⟨equal,time⟩ := D.interior_injective e f s t hs ht same
      exact ⟨congrArg Sum.inl equal,time⟩
    · exact (oldInterior e s hs j (same.symm ▸ edgeIn j f t)).elim
    · exact (oldInterior f t ht i (same ▸ edgeIn i e s)).elim
    · rcases eq_or_ne i j with rfl | other
      · obtain ⟨equal,time⟩ := (C i).interior_injective e f s t hs ht same
        exact ⟨congrArg (fun f => Sum.inr (i,f)) equal,time⟩
      · exact (disjoint_left.mp (separated other) (edgeIn i e s) (same.symm ▸ edgeIn j f t)).elim
  · rintro (e | ⟨i,e⟩) t proper (v | ⟨j,w⟩) same
    · exact D.interior_avoids e t proper v same
    · exact oldInterior e t proper j (same.symm ▸ siteIn j (.inr w))
    · exact copyInterior i e t proper (same.symm ▸ oldSite v)
    · rcases eq_or_ne i j with rfl | other
      · exact (C i).interior_avoids e t proper (.inr w) same
      · exact disjoint_left.mp (separated other) (edgeIn i e t) (same.symm ▸ siteIn j (.inr w))

/-- Attaching boundary copies adds their supports to the support of the drawing. -/
theorem attachBoundaryCopies_support (D : PlaneDrawing G) (C : J → PlaneDrawing H) (pins : J → B ↪ V)
    (read : ∀ i b, (C i).point (.inl b) = D.point (pins i b))
    (overlap : ∀ i, D.support ∩ (C i).support ⊆ range (D.point ∘ pins i))
    (separated : Pairwise fun i j => Disjoint (C i).support (C j).support) :
    (D.attachBoundaryCopies C pins read overlap separated).support = D.support ∪ ⋃ i, (C i).support := by
  ext p
  constructor
  · rintro (⟨v,rfl⟩ | curves)
    · rcases v with v | ⟨i,w⟩
      · exact Or.inl (Or.inl ⟨v,rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i,Or.inl ⟨.inr w,rfl⟩⟩)
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp curves
      rcases e with e | ⟨i,e⟩
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i,Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)⟩)
  · rintro (old | localCopy)
    · rcases old with ⟨v,rfl⟩ | traces
      · exact Or.inl ⟨.inl v,rfl⟩
      · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp traces
        exact Or.inr (mem_iUnion.mpr ⟨.inl e,t,rfl⟩)
    · obtain ⟨i,found⟩ := mem_iUnion.mp localCopy
      rcases found with ⟨v,rfl⟩ | traces
      · rcases v with b | w
        · exact Or.inl ⟨.inl (pins i b),(read i b).symm⟩
        · exact Or.inl ⟨.inr (i,w),rfl⟩
      · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp traces
        exact Or.inr (mem_iUnion.mpr ⟨.inr (i,e),t,rfl⟩)

end PlaneDrawing
end PlanarHom.MultiGraph
