module

public import PlanarHom.RootedLoop

/-!
# The one-edge rooted pendant

This fixed rooted graph has one private vertex and one edge from the
root. Its straight-line drawing is planar, and its signature is the
row sum of the supplied interaction. It can be used by the existing
root-attachment compiler.
-/

@[expose] public section

noncomputable section
open unitInterval
namespace PlanarHom.RootedGraph
local instance (priority := 10000) rootedPendantDecEq
    (α : Type*) : DecidableEq α := Classical.decEq α

open MultiGraph

/-- Root and one private leaf, joined by one actual edge. -/
def singlePendant : RootedGraph (Fin 1) (Fin 1) where
  src _ := .inl PUnit.unit
  dst _ := .inr 0

def pendantPoint : PUnit ⊕ Fin 1 → Plane
  | .inl _ => (0, 0)
  | .inr _ => (1, 0)

def pendantCurve : C(I, Plane) where
  toFun t := ((t : ℝ), 0)
  continuous_toFun := by fun_prop

/-- A straight segment from the root to its leaf. -/
def singlePendantDrawing : PlaneDrawing singlePendant where
  point := pendantPoint
  point_injective := by
    intro u v h
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr b =>
        have hx := congrArg Prod.fst h
        norm_num [pendantPoint] at hx
    | inr a =>
      cases v with
      | inl b =>
        have hx := congrArg Prod.fst h
        norm_num [pendantPoint] at hx
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)
  curve _ := pendantCurve
  curve_zero _ := by
    change pendantCurve 0 = pendantPoint (.inl PUnit.unit)
    simp [pendantCurve, pendantPoint]
  curve_one _ := by
    change pendantCurve 1 = pendantPoint (.inr (0 : Fin 1))
    simp [pendantCurve, pendantPoint]
  interior_injective e f s t hs ht h := by
    refine ⟨Subsingleton.elim e f, ?_⟩
    apply Subtype.ext
    exact congrArg Prod.fst h
  interior_avoids e t ht v h := by
    cases v with
    | inl a =>
      have hx := congrArg Prod.fst h
      change (t : ℝ) = 0 at hx
      exact (ne_of_gt ht.1) hx
    | inr a =>
      have hx := congrArg Prod.fst h
      change (t : ℝ) = 1 at hx
      exact (ne_of_lt ht.2) hx

theorem singlePendant_planar : singlePendant.Planar :=
  ⟨singlePendantDrawing⟩

/-- Summing the private leaf gives the ordinary row sum. -/
theorem singlePendant_signature {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Matrix C C R) (i : C) :
    singlePendant.signature M (fun _ => 1) i =
      ∑ j : C, M i j := by
  unfold signature
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro assignment
  simp [singlePendant, extend, Equiv.funUnique, Equiv.piUnique]

end PlanarHom.RootedGraph
