module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceGroupRow
public import Mathlib.Data.Nat.ModEq

/-!
# Scalar conversion into one fixed cyclic modulus

For positive source and target moduli dividing a common modulus, a
source coordinate is represented by a scaled residue in the common
ring. A fixed coefficient compatibility equation converts a cyclic
homomorphism value into the same ring without changing its equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- The numeric compatibility equation for a source-factor scale,
row-target scale, and a common-modulus coefficient. -/
structure CommonModulusScalarCertificate
    (sourceModulus targetModulus commonModulus : ℕ)
    (generatorValue : ℕ) where
  sourcePositive : 0 < sourceModulus
  targetPositive : 0 < targetModulus
  commonPositive : 0 < commonModulus
  sourceScale : ℕ
  targetScale : ℕ
  coefficient : ℕ
  sourceFactor : commonModulus = sourceModulus * sourceScale
  targetFactor : commonModulus = targetModulus * targetScale
  compatible : coefficient * sourceScale =
    generatorValue * targetScale

/-- The common-modulus annihilator equation selects exactly the
scaled canonical source residues. This prevents extra coordinate
values in a modular system built from a product presentation. -/
theorem commonModulus_kernel_iff_scaledResidue
    (sourceModulus commonModulus sourceScale : ℕ)
    (hsource : 0 < sourceModulus)
    (hcommon : 0 < commonModulus)
    (hfactor : commonModulus = sourceModulus * sourceScale)
    (coordinate : ℕ) (hcoordinate : coordinate < commonModulus) :
    (sourceModulus * coordinate) % commonModulus = 0 ↔
      ∃ value < sourceModulus,
        coordinate = sourceScale * value := by
  have hscale : 0 < sourceScale := by
    by_contra h
    have hzero : sourceScale = 0 := by omega
    simp [hzero] at hfactor
    omega
  constructor
  · intro hkernel
    have hdiv : sourceScale ∣ coordinate := by
      apply (mul_dvd_mul_iff_left
        (Nat.ne_of_gt hsource)).mp
      rw [← hfactor]
      exact Nat.dvd_of_mod_eq_zero hkernel
    obtain ⟨value, hvalue⟩ := hdiv
    have hbound : value < sourceModulus := by
      apply (Nat.mul_lt_mul_left hscale).mp
      calc
        sourceScale * value = coordinate := hvalue.symm
        _ < commonModulus := hcoordinate
        _ = sourceScale * sourceModulus := by
          rw [hfactor, Nat.mul_comm]
    exact ⟨value, hbound, hvalue⟩
  · rintro ⟨value, _, rfl⟩
    rw [hfactor]
    have hmultiple :
        sourceModulus * (sourceScale * value) =
          (sourceModulus * sourceScale) * value := by ring
    rw [hmultiple]
    exact Nat.mul_mod_right _ _

/-- The image of one of a homomorphism from `ZMod m` to `ZMod q`
obeys the divisibility condition needed by the common-modulus
coefficient. -/
theorem cyclicHom_generator_divisible
    (sourceModulus targetModulus : ℕ)
    (htarget : 0 < targetModulus)
    (hom : ZMod sourceModulus →+ ZMod targetModulus) :
    targetModulus ∣ sourceModulus * (hom 1).val := by
  letI : NeZero targetModulus :=
    ⟨Nat.ne_of_gt htarget⟩
  have hsourceZero :
      sourceModulus • (1 : ZMod sourceModulus) = 0 := by
    simp [nsmul_eq_mul]
  have hhomZero :
      sourceModulus • hom (1 : ZMod sourceModulus) = 0 := by
    rw [← map_nsmul, hsourceZero, map_zero]
  have hcast :
      ((sourceModulus * (hom 1).val : ℕ) :
        ZMod targetModulus) = 0 := by
    calc
      _ = sourceModulus • hom (1 : ZMod sourceModulus) := by
        simp [nsmul_eq_mul]
      _ = 0 := hhomZero
  have hmod := congrArg ZMod.val hcast
  apply Nat.dvd_of_mod_eq_zero
  simpa only [ZMod.val_natCast, ZMod.val_zero] using hmod

/-- A fixed source/target factorization of the common modulus gives a
bounded integer coefficient certificate for every cyclic homomorphism.
Its coefficient is strictly smaller than the source order, hence
smaller than the common modulus. -/
theorem commonModulus_certificate_exists
    (sourceModulus targetModulus commonModulus : ℕ)
    (sourceScale targetScale : ℕ)
    (hsource : 0 < sourceModulus)
    (htarget : 0 < targetModulus)
    (hcommon : 0 < commonModulus)
    (hsourceFactor :
      commonModulus = sourceModulus * sourceScale)
    (htargetFactor :
      commonModulus = targetModulus * targetScale)
    (hom : ZMod sourceModulus →+ ZMod targetModulus) :
    ∃ C : CommonModulusScalarCertificate
        sourceModulus targetModulus commonModulus (hom 1).val,
      C.sourceScale = sourceScale ∧
      C.targetScale = targetScale ∧
      C.coefficient < commonModulus := by
  letI : NeZero targetModulus :=
    ⟨Nat.ne_of_gt htarget⟩
  have hdiv := cyclicHom_generator_divisible
    sourceModulus targetModulus htarget hom
  obtain ⟨coefficient, hcoefficient⟩ := hdiv
  have hcompatible :
      coefficient * sourceScale =
        (hom 1).val * targetScale := by
    apply Nat.mul_left_cancel htarget
    calc
      targetModulus * (coefficient * sourceScale) =
          (targetModulus * coefficient) * sourceScale := by ring
      _ = (sourceModulus * (hom 1).val) * sourceScale := by
        rw [← hcoefficient]
      _ = (hom 1).val *
          (sourceModulus * sourceScale) := by ring
      _ = (hom 1).val * commonModulus := by
        rw [← hsourceFactor]
      _ = (hom 1).val *
          (targetModulus * targetScale) := by
        rw [htargetFactor]
      _ = targetModulus *
          ((hom 1).val * targetScale) := by ring
  have hscale : 0 < sourceScale := by
    by_contra h
    have hzero : sourceScale = 0 := by omega
    simp [hzero] at hsourceFactor
    omega
  have hcoefficientSource : coefficient < sourceModulus := by
    apply (Nat.mul_lt_mul_left htarget).mp
    calc
      targetModulus * coefficient =
          sourceModulus * (hom 1).val := hcoefficient.symm
      _ < sourceModulus * targetModulus := by
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hsource
      _ = targetModulus * sourceModulus := by ring
  have hsourceCommon : sourceModulus ≤ commonModulus := by
    rw [hsourceFactor]
    nlinarith
  refine ⟨{
    sourcePositive := hsource
    targetPositive := htarget
    commonPositive := hcommon
    sourceScale := sourceScale
    targetScale := targetScale
    coefficient := coefficient
    sourceFactor := hsourceFactor
    targetFactor := htargetFactor
    compatible := hcompatible
  }, rfl, rfl, lt_of_lt_of_le hcoefficientSource hsourceCommon⟩

end SymPlGH.Bridge
