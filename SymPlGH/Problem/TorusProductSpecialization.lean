module

public import SymPlGH.Core.TorusCharacterFactorization
public import PlanarHom.ProductCompatibility
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Cost-compatible specialization of torus tables

Each unit character extends by zero on the coefficient field.
Applying it to an entire source table preserves product collisions
and zero support, including entries outside the selected shores.
One finite family of such single-table specializations factors any
point satisfying all the saturated relations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom.ProductCompatibility
open scoped Classical BigOperators

variable {K L I : Type*} [Field K] [Field L]

/-- Extend a multiplicative map on units across the unique zero. -/
def zeroExtendedUnitCharacter (ψ : Kˣ →* Lˣ) : K →*₀ L :=
  let left : WithZero Kˣ ≃* K := WithZero.withZeroUnitsEquiv
  let right : WithZero Lˣ ≃* L := WithZero.withZeroUnitsEquiv
  {
    toMonoidHom := right.toMonoidHom.comp ((WithZero.map' ψ).toMonoidHom.comp left.symm.toMonoidHom)
    map_zero' := by
      change right (WithZero.map' ψ (left.symm 0)) = 0
      have zero : left.symm 0 = 0 := by apply left.injective; simp [left, WithZero.withZeroUnitsEquiv]
      rw [zero, map_zero]
      rfl
  }

/-- The zero-extended character agrees with the unit character on units. -/
theorem zeroExtendedUnitCharacter_unit (ψ : Kˣ →* Lˣ) (u : Kˣ) :
    zeroExtendedUnitCharacter ψ (u : K) = (ψ u : L) := by
  change WithZero.withZeroUnitsEquiv
    (WithZero.map' ψ (WithZero.withZeroUnitsEquiv.symm (u : K))) = _
  rw [WithZero.withZeroUnitsEquiv_symm_apply_coe]
  rfl

/-- A zero-preserving specialization of embedded values preserves the
product classes in the exact working field. -/
theorem hasProductMaps_of_embedded_monoidWithZeroHom
    {K L I : Type} [Field K] [Field L] (embed : K →+* L)
    (A B : I → K) (ψ : L →*₀ L) (read : ∀ i, embed (B i) = ψ (embed (A i))) :
    HasProductMaps A B := by
  apply hasProductMaps_of_compatible
  intro xs ys _ _ _ equal
  have readProduct (zs : List I) : embed ((zs.map B).prod) = ψ (embed ((zs.map A).prod)) := by
    induction zs with
    | nil => simp
    | cons c zs ih => simp only [List.map_cons, List.prod_cons, map_mul, read, ih]
  apply embed.injective
  rw [readProduct, readProduct, equal]

end SymPlGH.TwoSorted
