module

public import SymPlGH.Problem.CaiChen.CaiChenGeneratorTupleExistence
public import SymPlGH.Core.Finite.FiniteRationalPhaseNormalization

/-!
# Pure normalization of printed purification tables

The free-coordinate prime product is a positive rational number, and
the phase coordinate is a root of unity. Each printed table is
therefore a finite family of rational-phase values. A positive integer
clears its denominators without changing Block Orthogonality.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ} {I J : Type*} [Fintype J]

/-- The components of the purification have rational phase. -/
theorem PurificationCoordinateData.component_rationalPhase
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : PurificationCoordinateData (J := J)
      P rowArity family)
    (index : I)
    (assignment : Fin (rowArity index + 1) → Fin d) :
    IsRationalPhaseValue
      (purificationOfValueGroup P
        (presentationComplexEmbedding P) rowArity family
        (data.character P rowArity family)
        (family index assignment)) := by
  by_cases hzero : family index assignment = 0
  · left
    simpa [hzero] using
      purificationOfValueGroup_zero P
        (presentationComplexEmbedding P) rowArity family
          (data.character P rowArity family)
  · right
    let g : familyValueGroup P rowArity family :=
      ⟨Units.mk0 (family index assignment) hzero,
        familyValue_mem_group P rowArity family
          index assignment hzero⟩
    let magnitude : ℚ :=
      ((Core.finiteRationalPrimeCharacter J
        (data.exponent g) : ℚˣ) : ℚ)
    let phase : ℂ := ((data.phase g : ℂˣ) : ℂ)
    have hmagPositive : 0 < magnitude :=
      Core.finiteRationalPrimeCharacter_pos J (data.exponent g)
    have hphase : IsOfFinOrder phase :=
      (Units.coeHom ℂ).isOfFinOrder
        (data.phase_finiteOrder g)
    have hprime :
        ((Core.finitePrimeCharacter J
          (data.exponent g) : ℂˣ) : ℂ) =
            (magnitude : ℂ) := by
      have h := congrArg (fun unit : ℂˣ => (unit : ℂ))
        (Core.finitePrimeCharacter_eq_rationalMap
          J (data.exponent g))
      simpa [Core.rationalUnitsToComplex, magnitude] using h
    refine ⟨magnitude, hmagPositive, phase, hphase, ?_⟩
    calc
      purificationOfValueGroup P
          (presentationComplexEmbedding P) rowArity family
          (data.character P rowArity family)
          (family index assignment) =
        ((data.character P rowArity family g : ℂˣ) : ℂ) :=
          purificationOfValueGroup_family_nonzero
            P (presentationComplexEmbedding P)
              rowArity family
              (data.character P rowArity family)
              index assignment hzero
      _ = ((Core.finitePrimeCharacter J
            (data.exponent g) : ℂˣ) : ℂ) * phase := rfl
      _ = (magnitude : ℂ) * phase := by rw [hprime]

/-- Every printed component of an admissible joint purification has
one positive integer denominator-clearing factor. -/
theorem AdmissibleGeneratorTuple.exists_pure_normalization
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : AdmissibleGeneratorTuple (J := J)
      P rowArity family)
    (index : I) :
    ∃ scale : ℕ, 0 < scale ∧
      ∀ assignment,
        IsPureComplexValue
          ((scale : ℂ) *
            data.printedTable P rowArity family
              index assignment) := by
  let coordinate :=
    (data.toGeneratorDecomposition P rowArity family).toCoordinateData
      P rowArity family
  exact finite_rationalPhase_normalization
    (data.printedTable P rowArity family index)
    (fun assignment => coordinate.component_rationalPhase
      P rowArity family index assignment)

end SymPlGH.Problem
