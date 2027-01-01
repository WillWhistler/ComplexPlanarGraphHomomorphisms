module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram

/-!
# Testing a quadratic radical character on printed generators

A Smith coset for the homogeneous Gram system supplies a short,
possibly redundant generator list for the radical preimage. The
phase is a character on that subgroup, so its values on those
generators decide whether the entire radical contribution cancels.
This file proves the algebraic test independently of the paid Smith
printer and the fixed-field phase reconstruction.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

private theorem addChar_pi_zmod_trivial_iff_units
    (modulus count : ℕ) [NeZero modulus]
    (character : AddChar (Fin count → ZMod modulus) Circle) :
    (∀ coefficients, character coefficients = 1) ↔
      ∀ index : Fin count,
        character (groupCopyCyclicUnit modulus count index) = 1 := by
  constructor
  · intro hall index
    exact hall _
  · intro hunits coefficients
    have hdecompose : coefficients =
        ∑ index : Fin count,
          (coefficients index).val •
            groupCopyCyclicUnit modulus count index := by
      calc
        coefficients = ∑ index : Fin count,
            (coefficients index) •
              groupCopyCyclicUnit modulus count index :=
          pi_eq_sum_univ coefficients
        _ = _ := by
          apply Finset.sum_congr rfl
          intro index _
          rw [← ZMod.natCast_zmod_val (coefficients index)]
          funext coordinate
          simp [groupCopyCyclicUnit, ZMod.cast_id]
    have hzero : character.toAddMonoidHom coefficients = 0 := by
      rw [hdecompose, map_sum]
      apply Finset.sum_eq_zero
      intro index _
      change character
        ((coefficients index).val •
          groupCopyCyclicUnit modulus count index) = 1
      rw [AddChar.map_nsmul_eq_pow, hunits index]
      simp
    exact hzero

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- The radical character is trivial exactly when it is trivial on
the images of a short cyclic generating list. The map may have
arbitrarily many relations; only its range on the radical matters. -/
theorem GroupCopyQuadraticPhase.radical_phase_one_iff_generator_units
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus count : ℕ) [NeZero modulus]
    (generators : (Fin count → ZMod modulus) →+ L)
    (himage : ∀ coefficients,
      generators coefficients ∈ hphase.radical)
    (hcover : ∀ r ∈ hphase.radical,
      ∃ coefficients, generators coefficients = r) :
    (∀ r ∈ hphase.radical, phase r = 1) ↔
      ∀ index : Fin count,
        phase (generators
          (groupCopyCyclicUnit modulus count index)) = 1 := by
  let radical := hphase.radical
  let character := groupQuadraticRadicalCharacter
    (groupCopyCirclePhase hphase.norm_one)
    hphase.circle_at_zero hphase.circle_polar_left
  let restricted : (Fin count → ZMod modulus) →+
      radical :=
    { toFun := fun coefficients =>
        ⟨generators coefficients, himage coefficients⟩
      map_zero' := by
        ext
        simp
      map_add' := by
        intro left right
        ext
        simp }
  let pulled : AddChar (Fin count → ZMod modulus) Circle :=
    { toFun := fun coefficients =>
        character (restricted coefficients)
      map_zero_eq_one' := by
        change character (restricted 0) = 1
        rw [map_zero]
        exact AddChar.map_zero_eq_one character
      map_add_eq_mul' := by
        intro left right
        change character (restricted (left + right)) =
          character (restricted left) *
            character (restricted right)
        rw [map_add]
        exact AddChar.map_add_eq_mul character _ _ }
  have hcharacter (r : radical) :
      character r = 1 ↔ phase r.val = 1 := by
    constructor
    · intro h
      change groupCopyCirclePhase hphase.norm_one r.val = 1 at h
      have hc := congrArg (fun z : Circle => (z : ℂ)) h
      simpa only [groupCopyCirclePhase_coe, Circle.coe_one] using hc
    · intro h
      apply Circle.coe_injective
      change (groupCopyCirclePhase hphase.norm_one r.val : ℂ) =
        (1 : ℂ)
      simpa only [groupCopyCirclePhase_coe, Circle.coe_one]
        using h
  constructor
  · intro hall index
    exact hall _ (himage _)
  · intro hunits r hr
    obtain ⟨coefficients, hcoefficients⟩ := hcover r hr
    have hunitCircle :
        ∀ index : Fin count,
          pulled (groupCopyCyclicUnit modulus count index) = 1 := by
      intro index
      exact (hcharacter
        (restricted
          (groupCopyCyclicUnit modulus count index))).2
        (hunits index)
    have hall :=
      (addChar_pi_zmod_trivial_iff_units
        modulus count pulled).2 hunitCircle coefficients
    have hphaseOne :=
      (hcharacter (restricted coefficients)).1 hall
    simpa [restricted, hcoefficients] using hphaseOne

end SymPlGH.Core
