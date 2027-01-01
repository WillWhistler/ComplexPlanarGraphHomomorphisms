module

public import SymPlGH.Core.Finite.FiniteGroupCopySchurRemainderCoordinates

/-!
# Finite cyclic coordinate shifts from basis coefficients

The paid Schur row writes one correction coefficient for each
surviving generator. These coefficients determine an additive map on
all surviving words. This file supplies the map and its basis law for
both cyclic and two-generator pivot blocks.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- Extend a printed correction row to an additive shift on every
coefficient word over the fixed modulus. -/
def groupCopyZModBasisShiftHom
    {M : Type*} [AddCommGroup M]
    (modulus count : ℕ) [Module (ZMod modulus) M]
    (basisShift : Fin count → M) :
    (Fin count → ZMod modulus) →+ M where
  toFun coefficients :=
    ∑ i : Fin count, coefficients i • basisShift i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_smul,
      Finset.sum_add_distrib]

/-- The basis shift map sends coefficients to the combination of the shifts. -/
@[simp] theorem groupCopyZModBasisShiftHom_apply
    {M : Type*} [AddCommGroup M]
    (modulus count : ℕ) [Module (ZMod modulus) M]
    (basisShift : Fin count → M)
    (coefficients : Fin count → ZMod modulus) :
    groupCopyZModBasisShiftHom modulus count basisShift
      coefficients =
      ∑ i : Fin count, coefficients i • basisShift i := rfl

/-- The basis shift homomorphism sends the `i`-th unit vector to the `i`-th shift. -/
@[simp] theorem groupCopyZModBasisShiftHom_basis
    {M : Type*} [AddCommGroup M]
    (modulus count : ℕ) [Module (ZMod modulus) M]
    (basisShift : Fin count → M) (i : Fin count) :
    groupCopyZModBasisShiftHom modulus count basisShift
      (groupCopyCyclicUnit modulus count i) =
        basisShift i := by
  simp [groupCopyZModBasisShiftHom,
    groupCopyCyclicUnit]

end SymPlGH.Core
