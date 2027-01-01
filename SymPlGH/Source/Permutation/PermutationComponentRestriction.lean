module

public import SymPlGH.Source.Permutation.PermutationComponentEulerParity
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity

/-!
# Restrict a planar permutation system to one actual component

The original flag inclusion preserves both rotations and the edge
pairing. The component quotient has one point, and the plane Euler
measure specializes from the whole system.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm
open scoped Classical

variable {D : Type*} (S : PermutationSystem D)

/-- The restriction to a component is connected. -/
theorem componentSystem_connected (seed : D)
    (x y : S.ComponentDarts (Quotient.mk _ seed)) :
    (S.componentSystem (Quotient.mk _ seed)).Connected x y := by
  classical
  let c : S.ComponentQuotient := Quotient.mk _ seed
  let p := S.ComponentOrbitPredicate c
  let left := S.component_left_iff c
  let right := S.component_right_iff c
  have joined : S.Connected x.val y.val := Quotient.exact (x.prop.trans y.prop.symm)
  let iso := S.invariantPartitionIsomorphism p left right
  have copied := (iso.connected_iff (.inl x) (.inl y)).mpr
    (show S.Connected x.val y.val from joined)
  exact (sum_connected_iff _ _ (.inl x) (.inl y)).mp copied

/-- The restriction to a component has one component. -/
theorem componentSystem_count (seed : D) :
    (S.componentSystem (Quotient.mk _ seed)).componentCount = 1 := by
  let c : S.ComponentQuotient := Quotient.mk _ seed
  let root : S.ComponentDarts c := ⟨seed,rfl⟩
  let _ : Unique (S.componentSystem c).ComponentQuotient := {
    default := Quotient.mk _ root
    uniq q := Quotient.inductionOn q (fun other =>
      Quotient.sound (S.componentSystem_connected seed other root))
  }
  exact Nat.card_unique

/-- The restriction to a component keeps the vertices. -/
theorem componentSystem_vertex_iff (c : S.ComponentQuotient) (x y : S.ComponentDarts c) :
    (S.componentSystem c).left.SameCycle x y ↔ S.left.SameCycle x.val y.val :=
  Equiv.Perm.sameCycle_subtypePerm (h := S.component_left_iff c)

/-- The restriction to a component keeps the faces. -/
theorem componentSystem_face_iff (c : S.ComponentQuotient) (x y : S.ComponentDarts c) :
    ((S.componentSystem c).left * (S.componentSystem c).right).SameCycle x y ↔
      (S.left * S.right).SameCycle x.val y.val := by
  change (S.left.subtypePerm (S.component_left_iff c) *
    S.right.subtypePerm (S.component_right_iff c)).SameCycle x y ↔ _
  rw [Equiv.Perm.subtypePerm_mul]
  exact Equiv.Perm.sameCycle_subtypePerm

variable [Fintype D] [DecidableEq D]

/-- The restriction of a planar system to a component is planar. -/
theorem componentSystem_planar (c : S.ComponentQuotient)
    (paired : Function.Involutive S.right) (fixedPointFree : ∀ d, S.right d ≠ d)
    (plane : S.planarEulerMeasure = 0) :
    (S.componentSystem c).planarEulerMeasure = 0 := by
  let order : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  have plane' : @planarEulerMeasure D _ order.toDecidableEq S = 0 :=
    (planarEulerMeasure_eq_of_instances S _ _ _ _).trans plane
  have partPlanar := @invariantPart_planarEulerMeasure_zero D _ order.toDecidableEq order S
    (fun z => (Quotient.mk _ z : S.ComponentQuotient) = c)
    (S.component_left_iff c) (S.component_right_iff c) paired fixedPointFree plane'
  refine Eq.trans ?_ partPlanar
  exact planarEulerMeasure_eq_of_instances (S.componentSystem c) _ _ _ _

end SymPlGH.Source.PermutationSystem
