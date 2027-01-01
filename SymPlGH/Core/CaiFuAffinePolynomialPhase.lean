module

public import SymPlGH.Core.CaiFuAffineParityPhase

/-!
# The polynomial form of Cai–Fu affine phases

Definition 2.9 of Cai and Fu (arXiv:1603.07046) uses a mod-four
multilinear quadratic polynomial whose mixed coefficients are even.
The following constructors compile exactly those unary and mixed
terms to the Boolean quadratic-phase interface.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The polarisation identity for the lift from `ZMod 2` to `ZMod 4`. -/
theorem z4OfF2_unary_polar
    (coefficient : ZMod 4) (a b : ZMod 2) :
    coefficient * z4OfF2 (a + b) =
      coefficient * z4OfF2 a + coefficient * z4OfF2 b +
        evenLift ((coefficient.val : ZMod 2) * a * b) := by
  fin_cases coefficient <;> fin_cases a <;> fin_cases b <;> decide

/-- The diagonal polar term of a mod-four unary coefficient. -/
noncomputable def affineUnaryPolar
    (coefficient : ZMod 4)
    (linear : V →ₗ[ZMod 2] ZMod 2) : BilinForm (ZMod 2) V :=
  BilinForm.linMulLin ((coefficient.val : ZMod 2) • linear) linear

/-- One term `aᵢ xᵢ` of the Cai–Fu polynomial. -/
noncomputable def affineUnaryPhase
    (coefficient : ZMod 4)
    (linear : V →ₗ[ZMod 2] ZMod 2) :
    BooleanModFourQuadratic (affineUnaryPolar coefficient linear) where
  toFun x := coefficient * z4OfF2 (linear x)
  polar x y := by
    rw [map_add]
    change coefficient * z4OfF2 (linear x + linear y) =
      coefficient * z4OfF2 (linear x) +
        coefficient * z4OfF2 (linear y) +
          evenLift ((coefficient.val : ZMod 2) * linear x * linear y)
    exact z4OfF2_unary_polar coefficient (linear x) (linear y)

/-- The unary phase of `x` is the coefficient times the lift of `linear x`. -/
@[simp] theorem affineUnaryPhase_apply
    (coefficient : ZMod 4)
    (linear : V →ₗ[ZMod 2] ZMod 2) (x : V) :
    affineUnaryPhase coefficient linear x =
      coefficient * z4OfF2 (linear x) := rfl

/-- The symmetric polar form of a mixed coefficient `2bᵢⱼ xᵢ xⱼ`. -/
noncomputable def affineCrossPolar
    (coefficient : ZMod 2)
    (left right : V →ₗ[ZMod 2] ZMod 2) :
    BilinForm (ZMod 2) V :=
  BilinForm.linMulLin (coefficient • left) right +
    BilinForm.linMulLin (coefficient • right) left

/-- One even mixed term of the Cai–Fu polynomial. -/
noncomputable def affineCrossPhase
    (coefficient : ZMod 2)
    (left right : V →ₗ[ZMod 2] ZMod 2) :
    BooleanModFourQuadratic (affineCrossPolar coefficient left right) where
  toFun x := evenLift (coefficient * left x * right x)
  polar x y := by
    rw [map_add, map_add]
    change evenLift (coefficient * (left x + left y) *
        (right x + right y)) =
      evenLift (coefficient * left x * right x) +
        evenLift (coefficient * left y * right y) +
          evenLift (coefficient * left x * right y +
            coefficient * right x * left y)
    rw [← evenLift_add, ← evenLift_add]
    congr 1
    ring

/-- The cross phase of `x` is the even lift of the product of the two linear forms. -/
@[simp] theorem affineCrossPhase_apply
    (coefficient : ZMod 2)
    (left right : V →ₗ[ZMod 2] ZMod 2) (x : V) :
    affineCrossPhase coefficient left right x =
      evenLift (coefficient * left x * right x) := rfl

end SymPlGH.Core

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped BigOperators

/-- Read one coordinate of a Boolean vector as a linear form. -/
def affineCoordinateLinear {n : ℕ} (index : Fin n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x index
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pairs of distinct coordinates in the order used by the
multilinear polynomial. -/
def affinePolynomialPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun pair => pair.1 < pair.2)

/-- Coefficients of Cai and Fu's Definition 2.9 polynomial.  Only the
`i < j` entries of `cross` are read. -/
structure CaiFuAffinePolynomial (n : ℕ) where
  constant : ZMod 4
  unary : Fin n → ZMod 4
  cross : Fin n → Fin n → ZMod 2

/-- The printed mod-four polynomial, including its constant term. -/
def CaiFuAffinePolynomial.rawExponent {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) (x : Fin n → ZMod 2) :
    ZMod 4 :=
  coeff.constant +
    ((∑ index : Fin n,
        coeff.unary index * z4OfF2 (x index)) +
      ∑ pair ∈ affinePolynomialPairs n,
        evenLift (coeff.cross pair.1 pair.2 *
          x pair.1 * x pair.2))

/-- The polar form forced by all unary and even mixed coefficients. -/
noncomputable def CaiFuAffinePolynomial.polar {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) :
    BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  (∑ index : Fin n,
      affineUnaryPolar (coeff.unary index)
        (affineCoordinateLinear index)) +
    ∑ pair ∈ affinePolynomialPairs n,
      affineCrossPolar (coeff.cross pair.1 pair.2)
        (affineCoordinateLinear pair.1)
        (affineCoordinateLinear pair.2)

/-- The normalized phase of the printed Cai–Fu polynomial. -/
noncomputable def CaiFuAffinePolynomial.phase {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) :
    BooleanModFourQuadratic coeff.polar :=
  (BooleanModFourQuadratic.finsetSum Finset.univ
    (fun index : Fin n =>
      affineUnaryPolar (coeff.unary index)
        (affineCoordinateLinear index))
    (fun index => affineUnaryPhase (coeff.unary index)
      (affineCoordinateLinear index))).add
    (BooleanModFourQuadratic.finsetSum (affinePolynomialPairs n)
      (fun pair => affineCrossPolar (coeff.cross pair.1 pair.2)
        (affineCoordinateLinear pair.1)
        (affineCoordinateLinear pair.2))
      (fun pair => affineCrossPhase (coeff.cross pair.1 pair.2)
        (affineCoordinateLinear pair.1)
        (affineCoordinateLinear pair.2)))

/-- The phase has exactly the nonconstant terms printed in Definition
2.9; no degree or polarization assumption remains to be supplied. -/
theorem CaiFuAffinePolynomial.rawExponent_eq {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) (x : Fin n → ZMod 2) :
    coeff.rawExponent x = coeff.constant + coeff.phase x := by
  simp [CaiFuAffinePolynomial.rawExponent,
    CaiFuAffinePolynomial.phase,
    BooleanModFourQuadratic.add_apply,
    BooleanModFourQuadratic.finsetSum_apply,
    affineCoordinateLinear]

end SymPlGH.Core
