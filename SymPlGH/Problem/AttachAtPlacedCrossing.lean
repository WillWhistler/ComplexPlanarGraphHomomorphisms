module

public import PlanarHom.RootedAttachmentTransport
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import Mathlib.Data.Finset.Sort
public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Source.Numeric.NumericSweptContactInsert
public import SymPlGH.Source.Map.MapSweptContactInsert
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
/-!
# Attach two measured graphs at their only contact

The common point is a vertex in both subdivisions. Every
other site and every subdivided curve retain their original
positions through the attachment.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V W E F : Type} {G : MultiGraph V E} {H : RootedGraph W F}
  (D : PlaneDrawing G) (Q : PlaneDrawing H) (v : V)

theorem point_in_support {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (v : V) :
    D.point v ∈ D.support := Or.inl (mem_range_self v)

theorem curve_in_support {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (e : E) (t : I) :
    D.curve e t ∈ D.support := Or.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)

/-- The actual geometric attachment, at the one shared point. -/
def attachAtPlacedRoot (same : D.point v = Q.point (.inl PUnit.unit))
    (only : D.support ∩ Q.support ⊆ {D.point v}) : PlaneDrawing (G.attachRooted H v) := by
  let point : V ⊕ W → Plane := Sum.elim D.point (Q.point ∘ Sum.inr)
  have onRight (x : PUnit ⊕ W) : point (attachRootedVertex v x) = Q.point x := by
    rcases x with (⟨⟩ | x)
    · exact same
    · rfl
  have equalOfCommon {p : Plane} (a : p ∈ D.support) (b : p ∈ Q.support) : p = D.point v :=
    mem_singleton_iff.mp (only ⟨a,b⟩)
  have leftClear (e : E) (t : I) (live : Inside t) : D.curve e t ∉ Q.support :=
    fun hit => D.interior_avoids e t live v (equalOfCommon (D.curve_in_support e t) hit)
  have rightClear (e : F) (t : I) (live : Inside t) : Q.curve e t ∉ D.support := fun hit =>
    Q.interior_avoids e t live (.inl PUnit.unit) ((equalOfCommon hit (Q.curve_in_support e t)).trans same)
  refine {
    point := point
    point_injective := ?_
    curve := Sum.elim D.curve Q.curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · rintro (x | x) (y | y) eq
    · exact congrArg Sum.inl (D.point_injective eq)
    · change D.point x = Q.point (.inr y) at eq
      have other := equalOfCommon (D.point_in_support x) (eq.symm ▸ Q.point_in_support (.inr y))
      exact (Sum.inr_ne_inl (Q.point_injective (eq.symm.trans (other.trans same)))).elim
    · change Q.point (.inr x) = D.point y at eq
      have other := equalOfCommon (eq.symm ▸ D.point_in_support y) (Q.point_in_support (.inr x))
      exact (Sum.inr_ne_inl (Q.point_injective (other.trans same))).elim
    · exact congrArg Sum.inr (Sum.inr.inj (Q.point_injective eq))
  · rintro (e | f)
    · exact D.curve_zero e
    · exact (Q.curve_zero f).trans (onRight (H.src f)).symm
  · rintro (e | f)
    · exact D.curve_one e
    · exact (Q.curve_one f).trans (onRight (H.dst f)).symm
  · rintro (e | e) (f | f) s t active live eq
    · obtain ⟨sameEdge,sameTime⟩ := D.interior_injective e f s t active live eq
      exact ⟨congrArg Sum.inl sameEdge,sameTime⟩
    · exact (leftClear e s active (eq.symm ▸ Q.curve_in_support f t)).elim
    · exact (rightClear e s active (eq.symm ▸ D.curve_in_support f t)).elim
    · obtain ⟨sameEdge,sameTime⟩ := Q.interior_injective e f s t active live eq
      exact ⟨congrArg Sum.inr sameEdge,sameTime⟩
  · rintro (e | e) t live (x | x) eq
    · exact D.interior_avoids e t live x eq
    · exact leftClear e t live (eq.symm ▸ Q.point_in_support (.inr x))
    · exact rightClear e t live (eq.symm ▸ D.point_in_support x)
    · exact Q.interior_avoids e t live (.inr x) eq

/-- Attaching at the placed root keeps the points of the original vertices. -/
@[simp] theorem attachAtPlacedRoot_point_original {same only} (a : V) :
    (D.attachAtPlacedRoot Q v same only).point (.inl a) = D.point a := rfl

/-- Attaching at the placed root draws the placed vertices as in the placed graph. -/
@[simp] theorem attachAtPlacedRoot_point_placed {same only} (a : W) :
    (D.attachAtPlacedRoot Q v same only).point (.inr a) = Q.point (.inr a) := rfl

/-- Attaching at the placed root keeps the curves of the original edges. -/
@[simp] theorem attachAtPlacedRoot_curve_original {same only} (e : E) :
    (D.attachAtPlacedRoot Q v same only).curve (.inl e) = D.curve e := rfl

/-- Attaching at the placed root draws the placed edges as in the placed graph. -/
@[simp] theorem attachAtPlacedRoot_curve_placed {same only} (e : F) :
    (D.attachAtPlacedRoot Q v same only).curve (.inr e) = Q.curve e := rfl

variable {H₀ : MultiGraph W F} (Q₀ : PlaneDrawing H₀) (w : W)

/-- The point and both families of original curves are retained
when joining at a specified vertex of each ordinary drawing. -/
def attachAtPlacedVertex (same : D.point v = Q₀.point w)
    (only : D.support ∩ Q₀.support ⊆ {D.point v}) : PlaneDrawing (G.attachRooted (H₀.atRoot w) v) := by
  let names := H₀.reindexEquiv (rootEquiv w) (Equiv.refl F)
  let rooted := Q₀.transport names
  have point : rooted.point (.inl PUnit.unit) = Q₀.point w := rfl
  have support : rooted.support = Q₀.support := Q₀.support_transport names
  exact D.attachAtPlacedRoot rooted v (same.trans point.symm) (support.symm ▸ only)

/-- Attaching at a placed vertex keeps the points of the original vertices. -/
@[simp] theorem attachAtPlacedVertex_point_original {same only} (a : V) :
    (D.attachAtPlacedVertex v Q₀ w same only).point (.inl a) = D.point a := rfl

/-- Attaching at a placed vertex keeps the curves of the original edges. -/
@[simp] theorem attachAtPlacedVertex_curve_original {same only} (e : E) :
    (D.attachAtPlacedVertex v Q₀ w same only).curve (.inl e) = D.curve e := rfl

/-- Attaching at a placed vertex draws the placed edges as in the placed graph. -/
@[simp] theorem attachAtPlacedVertex_curve_placed {same only} (e : F) :
    (D.attachAtPlacedVertex v Q₀ w same only).curve (.inr e) = Q₀.curve e := rfl

end PlanarHom.MultiGraph.PlaneDrawing
