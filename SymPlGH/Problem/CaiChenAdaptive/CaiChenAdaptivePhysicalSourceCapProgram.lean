module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalScalarBitCap
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-computable bit cap for adaptive physical search

The scalar evaluator's fixed output-growth constants and the public
checked CSP source determine one unary cap. The cap pays for every
actual marginal coordinate, the append-only registry, the bounded
stack, the exact partial cache, and the duplicate-free last row.
The cap program is total and polynomial-time for all encoded inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable abbrev BaseEncoding {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding

noncomputable abbrev CaiChenAdaptivePhysicalSourceCapProgram.SourceEncoding {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (BaseEncoding P L)
    (physicalTypeSearchSourceEncoding d)
open CaiChenAdaptivePhysicalSourceCapProgram

abbrev CaiChenAdaptivePhysicalSourceCapProgram.MarkersEncoding :=
  listBitEncoding unitBitEncoding

abbrev CaiChenAdaptivePhysicalSourceCapProgram.Unary := unaryNatBitEncoding

/-- The row-arity part of one public scalar input size. -/
noncomputable def adaptiveScalarInputRowPolynomial
    (d : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 *
      (Polynomial.X *
        Polynomial.C
          (finBitEncodingUniformBound d + 1) +
        Polynomial.C 1) +
    Polynomial.C
      (finBitEncodingUniformBound d + 3)

/-- The scalar input row polynomial at `n` is `4 * (n * (b + 1) + 1) + b + 3`, with `b` the uniform
    bound of `Fin d` encodings. -/
theorem adaptiveScalarInputRowPolynomial_eval
    (d n : ℕ) :
    (adaptiveScalarInputRowPolynomial d).eval n =
      4 * (n *
        (finBitEncodingUniformBound d + 1) + 1) +
        finBitEncodingUniformBound d + 3 := by
  simp [adaptiveScalarInputRowPolynomial]
  ring

/-- Fixed monomial supplied by the exact scalar program's
output-size witness. -/
noncomputable def adaptiveScalarOutputPolynomial
    (constant exponent : ℕ) : Polynomial ℕ :=
  Polynomial.C constant *
    (Polynomial.X + Polynomial.C 1) ^ exponent

/-- The scalar output polynomial at `inputBits` is `constant * (inputBits + 1) ^ exponent`. -/
theorem adaptiveScalarOutputPolynomial_eval
    (constant exponent inputBits : ℕ) :
    (adaptiveScalarOutputPolynomial
      constant exponent).eval inputBits =
        constant * (inputBits + 1) ^ exponent := by
  simp [adaptiveScalarOutputPolynomial]

/-- Registry contribution to the complete adaptive-state cap. -/
noncomputable def adaptiveRegistryBudgetPolynomial
    (d : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 *
    (Polynomial.C d *
      (Polynomial.C 2 *
        (Polynomial.C d *
          (Polynomial.X + Polynomial.C 1) +
          Polynomial.C 1) +
        Polynomial.C 1) +
      Polynomial.C 1)

/-- The registry budget polynomial at `scalarBits` is twice the registry bit budget. -/
theorem adaptiveRegistryBudgetPolynomial_eval
    (d scalarBits : ℕ) :
    (adaptiveRegistryBudgetPolynomial
      d).eval scalarBits =
        2 * adaptiveRegistryBitBudget
          d scalarBits := by
  simp [adaptiveRegistryBudgetPolynomial,
    adaptiveRegistryBitBudget]
  ring

/-- Stack, cache, and last-row contribution at fixed domain size. -/
noncomputable def adaptivePhysicalBudgetPolynomial
    (d : ℕ) : Polynomial ℕ := by
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let B : ℕ := finBitEncodingUniformBound d + 1
  let stack : Polynomial ℕ :=
    C 2 * ((X + C 1) *
      (C 5 + C 4 * (X * C B + C 1) +
        C 4 * C (d * B + 1) +
        C 2 * C (d *
          (2 * (d * B + 1) + 1) + 1) +
        C 1) + C 1)
  let cache : Polynomial ℕ :=
    C 2 * ((X + C 1) *
      (C 2 * (C (2 ^ d) *
        (C 2 * (C d * C B + C 1) + C 1) +
        C 1) + C 1) + C 1)
  exact C 4 + C 4 * stack + C 2 * cache +
    C (physicalTypeSearchRowBitBudget d)

/-- The physical budget polynomial at `n` is `4` plus four times the stack bit budget, twice the
    cache bit budget, and the row bit budget. -/
theorem adaptivePhysicalBudgetPolynomial_eval
    (d n : ℕ) :
    (adaptivePhysicalBudgetPolynomial d).eval n =
      4 +
        4 * physicalTypeSearchStackBitBudget d n +
        2 * adaptivePhysicalCacheBitBudget d n +
        physicalTypeSearchRowBitBudget d := by
  simp [adaptivePhysicalBudgetPolynomial,
    physicalTypeSearchStackBitBudget,
    adaptivePhysicalCacheBitBudget]
  ring

/-- Read the public code size and literal marker count, evaluate
the fixed scalar and physical budget polynomials, and print their
sum in unary. All polynomial coefficients depend only on the fixed
domain and the supplied scalar-program growth witness. -/
noncomputable def adaptivePhysicalSourceCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalarConstant exponent : ℕ) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      ℕ (SourceEncoding P L) Unary := by
  let In := SourceEncoding P L
  let B := BaseEncoding P L
  let F := physicalTypeSearchSourceEncoding d
  let M := MarkersEncoding
  let U := Unary
  let base : Program _ (CheckedRawCSP L × ℕ)
      In B := projectFirst B F
  let frame : Program _
      (List Unit × List (List (Fin d)))
      In F := projectSecond B F
  let markers : Program _ (List Unit)
      In M :=
    (projectFirst M
      (listBitEncoding
        (listBitEncoding
          (finBitEncoding d)))).comp frame
  let arity : Program _ ℕ In U :=
    (framedListLengthUnary unitBitEncoding).comp
      markers
  let baseBits : Program _ ℕ In U :=
    (physicalEncodingSizeUnary B).comp base
  let fourBase : Program _ ℕ In U :=
    mulUnary.comp
      ((constant In U 4).fanout baseBits)
  let rowPart : Program _ ℕ In U :=
    (fixedNaturalPolynomialEval
      (adaptiveScalarInputRowPolynomial d)).comp
        arity
  let scalarInputBits : Program _ ℕ In U :=
    addUnary.comp (fourBase.fanout rowPart)
  let scalarBits : Program _ ℕ In U :=
    (fixedNaturalPolynomialEval
      (adaptiveScalarOutputPolynomial
        scalarConstant exponent)).comp
          scalarInputBits
  let registryBudget : Program _ ℕ In U :=
    (fixedNaturalPolynomialEval
      (adaptiveRegistryBudgetPolynomial d)).comp
        scalarBits
  let physicalBudget : Program _ ℕ In U :=
    (fixedNaturalPolynomialEval
      (adaptivePhysicalBudgetPolynomial d)).comp
        arity
  exact addUnary.comp
    (registryBudget.fanout physicalBudget)

/-- The adaptive source cap is the search bit budget for the marker count and the scalar budget
    `scalarConstant * (B + 1) ^ exponent`, where `B` is the original scalar input bit budget. -/
@[simp] theorem adaptivePhysicalSourceCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalarConstant exponent : ℕ)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (adaptivePhysicalSourceCapProgram
      P L scalarConstant exponent).run
        (base, (markers, rows)) =
      adaptivePhysicalSearchBitBudget
        d markers.length
        (scalarConstant *
          (adaptiveOriginalScalarInputBitBudget
            P L base markers.length + 1) ^
          exponent) := by
  simp [adaptivePhysicalSourceCapProgram,
    adaptiveScalarInputRowPolynomial_eval,
    adaptiveScalarOutputPolynomial_eval,
    adaptiveRegistryBudgetPolynomial_eval,
    adaptivePhysicalBudgetPolynomial_eval,
    adaptiveOriginalScalarInputBitBudget,
    adaptivePhysicalSearchBitBudget]
  ring_nf

end SymPlGH.Problem.CaiChen
