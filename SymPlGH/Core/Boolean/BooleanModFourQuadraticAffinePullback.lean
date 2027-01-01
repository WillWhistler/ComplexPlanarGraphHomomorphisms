module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly
public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter

/-!
# Affine pullback of a Boolean mod-four quadratic phase

Translating the input by one fixed vector preserves the polar form.
After a linear pullback, the translated phase is again a mod-four
quadratic phase on the parameter space. Its constant factor is the
phase at the translation vector. This is the algebraic interface for
summing a phase over a parametrized affine support.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {V W : Type*}
variable [AddCommGroup V] [Module (ZMod 2) V]
variable [AddCommGroup W] [Module (ZMod 2) W]
variable {C : BilinForm (ZMod 2) V}

/-- Remove the constant term of a quadratic phase after an affine
parameter substitution `x ↦ offset + linear x`. -/
noncomputable def BooleanModFourQuadratic.affinePullback
    (Q : BooleanModFourQuadratic C)
    (offset : V) (linear : W →ₗ[ZMod 2] V) :
    BooleanModFourQuadratic
      (BooleanModFourQuadratic.pullbackPolar C linear) where
  toFun x := Q (offset + linear x) - Q offset
  polar x y := by
    rw [map_add]
    simp only [BooleanModFourQuadratic.pullbackPolar,
      LinearMap.BilinForm.comp_apply]
    have hsum := Q.polar (linear x) (linear y)
    have hleft := Q.polar offset (linear x)
    have hright := Q.polar offset (linear y)
    have htotal := Q.polar offset (linear x + linear y)
    rw [LinearMap.BilinForm.add_right, evenLift_add] at htotal
    rw [htotal, hsum, hleft, hright]
    abel

/-- The affine pullback of `Q` along `offset + linear` takes `x` to `Q (offset + linear x) - Q
    offset`. -/
@[simp] theorem BooleanModFourQuadratic.affinePullback_apply
    (Q : BooleanModFourQuadratic C)
    (offset : V) (linear : W →ₗ[ZMod 2] V)
    (x : W) :
    Q.affinePullback offset linear x =
      Q (offset + linear x) - Q offset := rfl

/-- Recover the original phase from its constant and pulled-back
quadratic part. -/
theorem BooleanModFourQuadratic.affinePullback_reconstruct
    (Q : BooleanModFourQuadratic C)
    (offset : V) (linear : W →ₗ[ZMod 2] V)
    (x : W) :
    Q (offset + linear x) =
      Q offset + Q.affinePullback offset linear x := by
  simp [BooleanModFourQuadratic.affinePullback_apply]

variable {K : Type*} [CommRing K]

/-- The constant phase of an affine support factors outside every
parameterized quadratic term. -/
theorem BooleanModFourQuadratic.fourthPhase_affinePullback
    (Q : BooleanModFourQuadratic C)
    (offset : V) (linear : W →ₗ[ZMod 2] V)
    (ι : K) (hι : ι ^ 2 = -1)
    (x : W) :
    fourthPhase ι (Q (offset + linear x)) =
      fourthPhase ι (Q offset) *
        fourthPhase ι (Q.affinePullback offset linear x) := by
  rw [Q.affinePullback_reconstruct offset linear x]
  exact fourthPhase_add ι hι _ _

/-- Exact finite phase-sum factorization for a supplied affine
parameterization. The parameter carrier may have any finite size. -/
theorem BooleanModFourQuadratic.affinePullback_sum
    [Fintype W]
    (Q : BooleanModFourQuadratic C)
    (offset : V) (linear : W →ₗ[ZMod 2] V)
    (ι : K) (hι : ι ^ 2 = -1) :
    (∑ x : W, fourthPhase ι (Q (offset + linear x))) =
      fourthPhase ι (Q offset) *
        ∑ x : W,
          fourthPhase ι (Q.affinePullback offset linear x) := by
  simp_rw [Q.fourthPhase_affinePullback offset linear ι hι]
  rw [Finset.mul_sum]

end SymPlGH.Core
