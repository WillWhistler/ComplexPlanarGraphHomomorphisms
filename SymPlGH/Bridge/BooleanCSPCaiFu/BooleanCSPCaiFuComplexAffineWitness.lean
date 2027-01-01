module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuQbarAffineFieldRealization
public import SymPlGH.Statement.QbarComplexEmbedding
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import Mathlib.Analysis.Complex.IsIntegral

/-!
# Cai–Fu's complex affine witness over an algebraic input language

Definition 2.10 uses the literal complex fourth root `Complex.I`.
The finite exact input presentation need not contain it. We recover
the scalar of a nonzero symbol from one supported table entry; for a
zero symbol we choose scalar zero. All resulting constants lie in the
fixed algebraic closure and hence in one finite extension.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open scoped Classical

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The literal complex form of Cai–Fu Definition 2.10 for every
symbol in the exact algebraic input language. -/
structure FixedLanguageCaiFuComplexAffineData where
  supportRows : (label : Fin language.signatureCount) → List BoolParityRow
  supportWidth : ∀ label, ∀ row ∈ supportRows label,
    row.1.length = language.arity label
  scalar : Fin language.signatureCount → ℂ
  phaseTerms : (label : Fin language.signatureCount) →
    List (AffineParityCoefficientTerm (language.arity label))
  exact : ∀ label assignment,
    qbarComplexEmbedding (P.intoQbar (language.signature label assignment)) =
      if ∀ row ∈ supportRows label,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (assignment port = 1))
      then scalar label * fourthPhase Complex.I
        (affineCoefficientRawExponent (phaseTerms label)
          (fun port => if assignment port = 1 then 1 else 0))
      else 0

/-- The fixed Qbar embedding has a preimage of the literal complex
fourth root. -/
noncomputable def caiFuQbarImaginary : Qbar :=
  Classical.choose (qbarEmbed_surjective_on_algebraic
    qbarComplexEmbedding Complex.I
      (Complex.isIntegral_I ℚ).isAlgebraic)

/-- The chosen algebraic imaginary unit is sent to `Complex.I` by the complex embedding. -/
@[simp] theorem caiFuQbarImaginary_embed :
    qbarComplexEmbedding caiFuQbarImaginary = Complex.I :=
  Classical.choose_spec (qbarEmbed_surjective_on_algebraic
    qbarComplexEmbedding Complex.I
      (Complex.isIntegral_I ℚ).isAlgebraic)

/-- The chosen algebraic imaginary unit satisfies `i ^ 2 = -1`. -/
theorem caiFuQbarImaginary_sq : caiFuQbarImaginary ^ 2 = -1 := by
  apply qbarComplexEmbedding.injective
  simpa only [map_pow, map_neg, map_one, caiFuQbarImaginary_embed]
    using Complex.I_sq

theorem fourthPhase_qbar_embed (a : ZMod 4) :
    qbarComplexEmbedding (fourthPhase caiFuQbarImaginary a) =
      fourthPhase Complex.I a := by
  simp [fourthPhase, caiFuQbarImaginary_embed]

/-- A symbol has a supported assignment; this also covers symbols
whose supported table is zero. -/
def FixedLanguageCaiFuComplexAffineData.HasSupport
    (data : FixedLanguageCaiFuComplexAffineData P language)
    (label : Fin language.signatureCount) : Prop :=
  ∃ assignment : Fin (language.arity label) → Fin 2,
    ∀ row ∈ data.supportRows label,
      BoolParityRow.Satisfied row
        (List.ofFn fun port => decide (assignment port = 1))

/-- Recover a Qbar scalar from one supported algebraic table value.
The empty-support case uses zero, which is exact there. -/
noncomputable def FixedLanguageCaiFuComplexAffineData.qbarScalar
    (data : FixedLanguageCaiFuComplexAffineData P language)
    (label : Fin language.signatureCount) : Qbar :=
  if h : data.HasSupport P language label then
    let assignment := Classical.choose h
    P.intoQbar (language.signature label assignment) /
      fourthPhase caiFuQbarImaginary
        (affineCoefficientRawExponent (data.phaseTerms label)
          (fun port => if assignment port = 1 then 1 else 0))
  else 0

/-- The algebraic scalar of a label embeds as the complex scalar on supported labels and as zero
    otherwise. -/
theorem FixedLanguageCaiFuComplexAffineData.qbarScalar_embed
    (data : FixedLanguageCaiFuComplexAffineData P language)
    (label : Fin language.signatureCount) :
    qbarComplexEmbedding (data.qbarScalar P language label) =
      if data.HasSupport P language label then data.scalar label else 0 := by
  classical
  unfold FixedLanguageCaiFuComplexAffineData.qbarScalar
  split_ifs with h
  · let assignment := Classical.choose h
    have hs := Classical.choose_spec h
    have he := data.exact label assignment
    rw [ite_eq_left hs] at he
    have hphase : fourthPhase Complex.I
        (affineCoefficientRawExponent (data.phaseTerms label)
          (fun port => if assignment port = 1 then 1 else 0)) ≠ 0 := by
      unfold fourthPhase
      exact pow_ne_zero _ Complex.I_ne_zero
    simp only [map_div₀, fourthPhase_qbar_embed]
    rw [he]
    exact mul_div_cancel_right₀ _ hphase
  · simp

/-- The complex witness gives the exact Qbar witness. No
algebraicity assumption on its written scalar is needed: an
arbitrary scalar attached to a zero symbol is replaced by zero. -/
noncomputable def FixedLanguageCaiFuComplexAffineData.toQbarAffineData
    (data : FixedLanguageCaiFuComplexAffineData P language) :
    FixedLanguageCaiFuQbarAffineData P language caiFuQbarImaginary where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar := data.qbarScalar P language
  phaseTerms := data.phaseTerms
  exact := by
    intro label assignment
    apply qbarComplexEmbedding.injective
    rw [data.exact label assignment]
    split_ifs with hs
    · have hsupport : data.HasSupport P language label :=
        ⟨assignment, hs⟩
      simp only [map_mul, fourthPhase_qbar_embed,
        data.qbarScalar_embed P language label, ite_eq_left hsupport]
    · simp

end SymPlGH.Bridge
