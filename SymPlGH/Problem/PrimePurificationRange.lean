module

public import SymPlGH.Problem.Nonplanar.NonplanarPrimePurifiedRows

/-!
# Prime-purified values in the source number field

The prime-coordinate character replaces the free coordinates by
rational prime products. Its torsion factor is the original field
value. Hence every occurring purified family value lies in the image
of the source field's complex embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem

open SymPlGH.Core

/-- Every value of a prime group purification on the family is the embedding of a field element. -/
theorem primeGroupPurification_family_in_range
    {d : ℕ} {I : Type*}
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification
      P embedding rowArity family pure)
    (i : I) (assignment : Fin (rowArity i + 1) → Fin d) :
    ∃ value : P.K,
      embedding value = pure (family i assignment) := by
  obtain ⟨ι, J, hι, hJ, prime, hprime,
    exponent, split, rfl⟩ := hpure
  letI : Fintype ι := hι
  letI : Fintype J := hJ
  by_cases hzero : family i assignment = 0
  · refine ⟨0, ?_⟩
    simp [hzero, purificationOfValueGroup_zero]
  · let groupValue : familyValueGroup P rowArity family :=
      ⟨Units.mk0 (family i assignment) hzero,
        familyValue_mem_group P rowArity family
          i assignment hzero⟩
    let torsionValue : familyValueGroup P rowArity family :=
      split.symm (1, (split groupValue).2)
    let rationalValue : ℚ :=
      ((finiteRationalPrimeCharacter J (split groupValue).1 : ℚˣ) : ℚ)
    refine ⟨algebraMap ℚ P.K rationalValue *
      ((torsionValue : P.Kˣ) : P.K), ?_⟩
    have hfamily := purificationOfValueGroup_family_nonzero
      P embedding rowArity family
      (splitPrimeCharacter J split
        (embeddedValueGroupCharacter P embedding rowArity family))
      i assignment hzero
    change embedding (algebraMap ℚ P.K rationalValue *
        ((torsionValue : P.Kˣ) : P.K)) =
      purificationOfValueGroup P embedding rowArity family
        (splitPrimeCharacter J split
          (embeddedValueGroupCharacter P embedding rowArity family))
        (family i assignment)
    rw [hfamily, map_mul]
    change embedding (algebraMap ℚ P.K rationalValue) *
      embedding ((torsionValue : P.Kˣ) : P.K) =
      ((finitePrimeCharacter J (split groupValue).1 *
        embeddedValueGroupCharacter P embedding rowArity family
          torsionValue : ℂˣ) : ℂ)
    rw [Units.val_mul]
    congr 1
    · rw [finitePrimeCharacter_eq_rationalMap]
      simp [rationalValue, rationalUnitsToComplex]

end SymPlGH.Problem
