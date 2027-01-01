module

public import SymPlGH.Problem.ThetaRayOrder
public import SymPlGH.Problem.PolygonalGermPreservation

/-!
# Opposite measured orders of three original embedded arcs

The arms may be curved away from their endpoint germs. The
polygonal replacement leaves their measured endpoint rays in
place, so opposite cyclic order belongs to the supplied drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart unitInterval

/-- Three embedded arcs meeting just at their two named hosts have
opposite cyclic orders in the actual measured outgoing directions.
The charts may use any allowed omitted poles. -/
theorem theta_cyclicRayOrder_of_paths {x y : Plane} (apart : x ≠ y) (arm : Fin 3 → Path x y)
    (simple : ∀ i, Function.Injective (arm i))
    (meet : ∀ i j, i ≠ j → ∀ s t : I, arm i s = arm j t → arm i s = x ∨ arm i s = y)
    (left right : Fin 3 → Plane)
    (leftNonzero : ∀ i, left i ≠ 0) (rightNonzero : ∀ i, right i ≠ 0)
    (leftGerm : ∀ i, StraightGerm (arm i) x (left i))
    (rightGerm : ∀ i, StraightGerm (arm i).symm y (right i))
    (p q : Plane) (pCircle : rayLength p = 1) (qCircle : rayLength q = 1)
    (pAway : ∀ i, circleRay (left i) ≠ p) (qAway : ∀ i, circleRay (right i) ≠ q) :
    let a (i : Fin 3) := height p (circleRay (left i))
    let b (i : Fin 3) := height q (circleRay (right i))
    CyclicHeightOrder (a 0) (a 1) (a 2) ↔ CyclicHeightOrder (b 0) (b 2) (b 1) := by
  let G : MultiGraph Bool (Fin 3) := ⟨fun _ => false,fun _ => true⟩
  have offLeft (i : Fin 3) (t : I) (inside : Inside t) : arm i t ≠ x := by
    intro equal
    have zero := simple i (equal.trans (arm i).source.symm)
    exact inside.1.ne' (congrArg Subtype.val zero)
  have offRight (i : Fin 3) (t : I) (inside : Inside t) : arm i t ≠ y := by
    intro equal
    have one := simple i (equal.trans (arm i).target.symm)
    exact inside.2.ne (congrArg Subtype.val one)
  let D : PlaneDrawing G := {
    point := fun b => if b then y else x
    point_injective := by
      intro a b equal
      cases a <;> cases b
      · rfl
      · exact (apart equal).elim
      · exact (apart equal.symm).elim
      · rfl
    curve := fun i => (arm i).toContinuousMap
    curve_zero := fun i => (arm i).source
    curve_one := fun i => (arm i).target
    interior_injective := by
      intro i j s t hs ht equal
      by_cases same : i = j
      · subst j
        exact ⟨rfl,simple i equal⟩
      · rcases meet i j same s t equal with atLeft | atRight
        · exact (offLeft i s hs atLeft).elim
        · exact (offRight i s hs atRight).elim
    interior_avoids := by
      intro i t inside v
      cases v
      · exact offLeft i t inside
      · exact offRight i t inside }
  let rays : Kasteleyn.Dart (Fin 3) → Plane := fun a => if a.2 then left a.1 else right a.1
  have nonzero (a : Kasteleyn.Dart (Fin 3)) : rays a ≠ 0 := by
    rcases a with ⟨i,b⟩
    cases b
    · exact rightNonzero i
    · exact leftNonzero i
  have germs (a : Kasteleyn.Dart (Fin 3)) :
      StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (rays a) := by
    rcases a with ⟨i,b⟩
    cases b
    · exact rightGerm i
    · exact leftGerm i
  obtain ⟨polygon,_,retained⟩ := D.exists_polygonalDrawing_along_germs (fun _ => Bool.false_ne_true) rays germs
  exact polygon.theta_cyclicRayOrder (x := false) (y := true) (by decide) id Function.injective_id
    (fun _ => rfl) (fun _ => rfl) rays nonzero retained p q pCircle qCircle pAway qAway

end PlanarHom.MultiGraph
