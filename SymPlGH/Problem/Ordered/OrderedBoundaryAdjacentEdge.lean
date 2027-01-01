module

public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import PlanarHom.FisherMonotonePath
public import PlanarHom.PlanarEdgeOperations

/-!
# Adding an edge between consecutive exposed vertices

The intervening boundary segment misses the old drawing.
An injective vertical shear raises the new edge's interior
while fixing all exposed points and their order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedBoundaryDrawing

open PlanarHom PlanarHom.MultiGraph Fisher Set unitInterval
open scoped Classical

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}

/-- Add exactly one occurrence at consecutive boundary positions.
All old edge names and all vertex names are retained. -/
def addAdjacentEdge (D : OrderedBoundaryDrawing G) (i : Fin (n-1)) :
    OrderedBoundaryDrawing (G.withEdge (.inl (pathSource i)) (.inl (pathTarget i))) := by
  let a := pathSource i
  let b := pathTarget i
  let port (j : Fin n) := D.drawing.point (.inl j)
  let l := (port a).1
  let r := (port b).1
  have order : StrictMono (fun j => (port j).1) := D.boundaryOrder
  have increasing : l < r := order (pathSource_lt_target i)
  let path : Path (port a) (port b) := {
    toContinuousMap := straightCurve (port a) (port b)
    source' := straightCurve_zero _ _
    target' := straightCurve_one _ _ }
  have injective : Function.Injective path :=
    straightCurve_injective 0 _ _ (by simpa [linearProjection] using increasing)
  have height (t : I) : (path t).2 = 0 := by
    change (straightCurve (port a) (port b) t).2 = 0
    simp only [straightCurve,ContinuousMap.coe_mk,Prod.snd_add,Prod.smul_snd,smul_eq_mul,port,
      D.boundaryAxis,mul_zero,zero_add]
  have inner (t : I) (ht : Inside t) : l < (path t).1 ∧ (path t).1 < r := by
    simpa [path,l,r,linearProjection] using
      straightCurve_projection_inside 0 (port a) (port b)
        (by simpa [linearProjection] using increasing) t ht
  have missesPoint (t : I) (ht : Inside t) (v : Fin n ⊕ V) :
      D.drawing.point v ≠ path t := by
    rcases v with j | v
    · exact (path_projection_avoids port 0 (by simpa [linearProjection] using order) i t ht j).symm
    · intro same
      exact (D.privateVertices v).ne' ((congrArg Prod.snd same).trans (height t))
  have clear (t : I) (ht : Inside t) : path t ∉ D.drawing.support := by
    rintro (⟨v,same⟩ | curves)
    · exact missesPoint t ht v same
    · obtain ⟨e,s,same⟩ := mem_iUnion.mp curves
      by_cases first : s = 0
      · rw [first,D.drawing.curve_zero] at same
        exact missesPoint t ht _ same
      by_cases last : s = 1
      · rw [last,D.drawing.curve_one] at same
        exact missesPoint t ht _ same
      have positive := D.privateCurves e s (PlaneDrawing.inside_of_ne_endpoints first last)
      exact positive.ne' ((congrArg Prod.snd same).trans (height t))
  let raw := D.drawing.withEdge path injective clear
  let rise (x : ℝ) := max (x-l) 0 * max (r-x) 0
  have nonnegative (x : ℝ) : 0 ≤ rise x := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have raised (x : ℝ) (low : l < x) (high : x < r) : 0 < rise x :=
    mul_pos (lt_of_lt_of_le (sub_pos.mpr low) (le_max_left _ _))
      (lt_of_lt_of_le (sub_pos.mpr high) (le_max_left _ _))
  have fixed (j : Fin n) : rise (port j).1 = 0 := by
    rcases le_or_gt j a with below | above
    · have lower : (port j).1 - l ≤ 0 := sub_nonpos.mpr (order.monotone below)
      simp only [rise,max_eq_right lower,zero_mul]
    · have later : b ≤ j := by
        change i.val + 1 ≤ j.val
        exact above
      have higher : r - (port j).1 ≤ 0 := sub_nonpos.mpr (order.monotone later)
      simp only [rise,max_eq_right higher,mul_zero]
  let lift : C(Plane,Plane) := {
    toFun := fun p => (p.1,p.2 + rise p.1)
    continuous_toFun := by unfold rise; fun_prop }
  have injectiveLift : Function.Injective lift := by
    intro p q same
    have x := congrArg Prod.fst same
    have y := congrArg Prod.snd same
    change p.1 = q.1 at x
    change p.2 + rise p.1 = q.2 + rise q.1 at y
    rw [x] at y
    exact Prod.ext x (add_right_cancel y)
  let drawing := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing raw lift injectiveLift
  refine ⟨drawing,?_,order,?_,?_⟩
  · intro j
    change (port j).2 + rise (port j).1 = 0
    rw [fixed,add_zero]
    exact D.boundaryAxis j
  · intro v
    change 0 < (D.drawing.point (.inr v)).2 + rise (D.drawing.point (.inr v)).1
    exact add_pos_of_pos_of_nonneg (D.privateVertices v) (nonnegative _)
  · rintro (e | _) t ht
    · change 0 < (D.drawing.curve e t).2 + rise (D.drawing.curve e t).1
      exact add_pos_of_pos_of_nonneg (D.privateCurves e t ht) (nonnegative _)
    · change 0 < (path t).2 + rise (path t).1
      rw [height,zero_add]
      exact raised _ (inner t ht).1 (inner t ht).2

end SymPlGH.OrderedBoundaryDrawing
