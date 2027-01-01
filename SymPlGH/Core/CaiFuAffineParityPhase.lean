module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly

/-!
# Affine parity phases over the Boolean field

Cai and Fu's affine signatures admit an equivalent description by sums
of affine Boolean forms in the exponent of a fourth root of unity
(arXiv:1603.07046, Definition 2.10).  This file turns each such form
into the mod-four quadratic phase consumed by the fixed-language
Gaussian evaluator.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The Boolean parity identity, evaluated in `ℤ/4ℤ`. -/
theorem z4OfF2_affine_add (a b c : ZMod 2) :
    z4OfF2 (a + b + c) - z4OfF2 c =
      (z4OfF2 (a + c) - z4OfF2 c) +
      (z4OfF2 (b + c) - z4OfF2 c) +
        evenLift (a * b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The polar form of one affine Boolean parity phase. -/
noncomputable def affineParityPolar
    (linear : V →ₗ[ZMod 2] ZMod 2) :
    BilinForm (ZMod 2) V :=
  BilinForm.linMulLin linear linear

/-- An affine Boolean parity phase, normalized to vanish at zero. -/
noncomputable def affineParityPhase
    (linear : V →ₗ[ZMod 2] ZMod 2) (offset : ZMod 2) :
    BooleanModFourQuadratic (affineParityPolar linear) where
  toFun x := z4OfF2 (linear x + offset) - z4OfF2 offset
  polar x y := by
    rw [map_add]
    change z4OfF2 (linear x + linear y + offset) - z4OfF2 offset =
      (z4OfF2 (linear x + offset) - z4OfF2 offset) +
      (z4OfF2 (linear y + offset) - z4OfF2 offset) +
        evenLift (linear x * linear y)
    exact z4OfF2_affine_add (linear x) (linear y) offset

/-- The affine parity phase of `x` is the lift of `linear x + offset` minus the lift of `offset`. -/
@[simp] theorem affineParityPhase_apply
    (linear : V →ₗ[ZMod 2] ZMod 2)
    (offset : ZMod 2) (x : V) :
    affineParityPhase linear offset x =
      z4OfF2 (linear x + offset) - z4OfF2 offset := rfl

end SymPlGH.Core

namespace SymPlGH.Core

open scoped BigOperators

/-- A fixed Boolean coefficient row, interpreted as a linear form. -/
def affineCoefficientLinear {n : ℕ} (coeff : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, coeff i * x i
  map_add' x y := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- One printed affine Boolean form in Cai and Fu's phase exponent. -/
structure AffineParityCoefficientTerm (n : ℕ) where
  coeff : Fin n → ZMod 2
  offset : ZMod 2

/-- The polar form of a finite sum of printed affine parity terms. -/
noncomputable def affineCoefficientPhasePolar {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n)) :
    LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  ∑ t : Fin terms.length,
    affineParityPolar (affineCoefficientLinear (terms.get t).coeff)

/-- The normalized mod-four phase of the printed affine parity terms. -/
noncomputable def affineCoefficientPhase {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n)) :
    BooleanModFourQuadratic (affineCoefficientPhasePolar terms) :=
  BooleanModFourQuadratic.finsetSum Finset.univ
    (fun t : Fin terms.length =>
      affineParityPolar (affineCoefficientLinear (terms.get t).coeff))
    (fun t => affineParityPhase
      (affineCoefficientLinear (terms.get t).coeff)
      (terms.get t).offset)

/-- The exponent as printed in Definition 2.10, including its constant. -/
def affineCoefficientRawExponent {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) : ZMod 4 :=
  ∑ t : Fin terms.length,
    z4OfF2 (affineCoefficientLinear (terms.get t).coeff x +
      (terms.get t).offset)

/-- The exponent contributed by the affine offsets alone. -/
def affineCoefficientOffsetExponent {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n)) : ZMod 4 :=
  ∑ t : Fin terms.length, z4OfF2 (terms.get t).offset

/-- The raw exponent of an affine parity coefficient at `x` is its offset exponent plus its phase
    at `x`. -/
theorem affineCoefficientRawExponent_eq {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent terms x =
      affineCoefficientOffsetExponent terms +
        affineCoefficientPhase terms x := by
  simp only [affineCoefficientRawExponent,
    affineCoefficientOffsetExponent, affineCoefficientPhase,
    BooleanModFourQuadratic.finsetSum_apply,
    affineParityPhase_apply]
  rw [← Finset.sum_add_distrib]
  congr 1
  funext t
  ring

end SymPlGH.Core
