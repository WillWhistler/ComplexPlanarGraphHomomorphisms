module

public import SymPlGH.Core.SplitPrimeCharacter

/-!
# Prime purification inside the original coefficient field

The free coordinates of the split value group map to rational prime
units, which live in every characteristic-zero field. The torsion
component is already a unit of the source field. Thus the prime
purification used for complex row geometry has an exact-field lift;
one does not need a new cyclotomic field merely to encode its values.
-/

@[expose] public section

namespace SymPlGH.Core

variable {F G T : Type*} [Field F] [CharZero F]
variable [CommGroup G] [CommGroup T]
variable (J : Type*) [Fintype J]

/-- Include rational units in a characteristic-zero field. -/
noncomputable def rationalUnitsToField : ℚˣ →* Fˣ :=
  Units.map (Rat.castHom F).toMonoidHom

/-- The distinct-prime character valued in the original exact field. -/
noncomputable def finitePrimeCharacterInField :
    (J → Multiplicative ℤ) →* Fˣ :=
  (rationalUnitsToField (F := F)).comp
    (finiteRationalPrimeCharacter J)

/-- Embedding the exact-field rational units gives the same complex
units as embedding them directly from the rationals. -/
theorem rationalUnitsToField_toComplex
    (embedding : F →+* ℂ) (unit : ℚˣ) :
    (Units.map embedding.toMonoidHom)
      (rationalUnitsToField (F := F) unit) =
        rationalUnitsToComplex unit := by
  apply Units.val_injective
  change embedding (unit : F) = ((unit : ℚ) : ℂ)
  simp

/-- The exact-field prime character is the complex prime
character after applying any complex embedding of the field. -/
theorem finitePrimeCharacterInField_toComplex
    (embedding : F →+* ℂ)
    (vector : J → Multiplicative ℤ) :
    (Units.map embedding.toMonoidHom)
      (finitePrimeCharacterInField (F := F) J vector) =
        finitePrimeCharacter J vector := by
  rw [finitePrimeCharacter_eq_rationalMap]
  exact rationalUnitsToField_toComplex (F := F) embedding
    (finiteRationalPrimeCharacter J vector)

/-- Keep the torsion component in the original field while replacing
the free component by rational prime units. -/
noncomputable def splitPrimeCharacterInField
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* Fˣ) : G →* Fˣ where
  toFun g :=
    finitePrimeCharacterInField (F := F) J (split g).1 *
      original (split.symm (1, (split g).2))
  map_one' := by
    change finitePrimeCharacterInField (F := F) J (split 1).1 *
      original (split.symm (1, (split 1).2)) = 1
    simp only [map_one, Prod.fst_one, Prod.snd_one, one_mul]
    change original (split.symm (1 : (J → Multiplicative ℤ) × T)) = 1
    simp
  map_mul' x y := by
    have hfactor :
        split.symm (1, (split (x * y)).2) =
          split.symm (1, (split x).2) *
            split.symm (1, (split y).2) := by
      calc
        split.symm (1, (split (x * y)).2) =
            split.symm ((1, (split x).2) * (1, (split y).2)) := by
          congr 1
          simp [map_mul]
        _ = _ := map_mul _ _ _
    change finitePrimeCharacterInField (F := F) J
        (split (x * y)).1 *
        original (split.symm (1, (split (x * y)).2)) = _
    rw [hfactor, map_mul]
    simp only [Prod.fst_mul, map_mul]
    ac_rfl

/-- Exact-field purification commutes with the complex embedding. -/
theorem splitPrimeCharacterInField_toComplex
    (embedding : F →+* ℂ)
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* Fˣ) (g : G) :
    (Units.map embedding.toMonoidHom)
      (splitPrimeCharacterInField (F := F) J split original g) =
        splitPrimeCharacter J split
          ((Units.map embedding.toMonoidHom).comp original) g := by
  change (Units.map embedding.toMonoidHom)
      (finitePrimeCharacterInField (F := F) J (split g).1 *
        original (split.symm (1, (split g).2))) =
      finitePrimeCharacter J (split g).1 *
        (Units.map embedding.toMonoidHom)
          (original (split.symm (1, (split g).2)))
  rw [map_mul, finitePrimeCharacterInField_toComplex]

end SymPlGH.Core
