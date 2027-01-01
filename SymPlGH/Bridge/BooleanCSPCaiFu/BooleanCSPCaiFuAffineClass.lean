module

public import SymPlGH.Core.CaiFuAffineParityPhase
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportTables
public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter

/-!
# Cai–Fu affine data for one fixed Boolean CSP language

Definition 2.10 of Cai and Fu (arXiv:1603.07046) describes their
affine class by affine support equations and a finite sum of affine
Boolean forms in the exponent of a fourth root of unity.  Their paper
proves this equivalent to the polynomial description in Definition 2.9.
This module compiles fixed coefficient rows in that description to the
quadratic-phase tables used by the fixed-language evaluator.

The rows and phase terms are part of the fixed language.  The field
presentation and fourth root are supplied, and the signature equation
is an explicit hypothesis on those rows and terms.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Cai–Fu affine-class data for every symbol of one fixed Boolean
language.  Each support row is an equation over `𝔽₂`; the final bit
of a row is the coefficient of the constant coordinate in `AX = 0`.
The exact equation permits zero scalar and empty support. -/
structure FixedLanguageCaiFuAffineData (ι : P.K) where
  supportRows : (label : Fin language.signatureCount) → List BoolParityRow
  supportWidth : ∀ label, ∀ row ∈ supportRows label,
    row.1.length = language.arity label
  scalar : Fin language.signatureCount → P.K
  phaseTerms : (label : Fin language.signatureCount) →
    List (AffineParityCoefficientTerm (language.arity label))
  exact : ∀ label assignment,
    language.signature label assignment =
      if ∀ row ∈ supportRows label,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (assignment port = 1))
      then scalar label * fourthPhase ι
        (affineCoefficientRawExponent (phaseTerms label)
          (fun port => if assignment port = 1 then 1 else 0))
      else 0

/-- Compile fixed Cai–Fu affine data to the Gaussian evaluator's
local support and quadratic-phase tables.  The offset of the affine
forms is absorbed into the fixed scalar for each language symbol. -/
noncomputable def FixedLanguageCaiFuAffineData.toSupportPhaseTables
    {ι : P.K} (data : FixedLanguageCaiFuAffineData P language ι)
    (hι : ι ^ 2 = -1) :
    FixedLanguageAffineSupportPhaseTables P language ι where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar label := data.scalar label *
    fourthPhase ι (affineCoefficientOffsetExponent (data.phaseTerms label))
  polar label := affineCoefficientPhasePolar (data.phaseTerms label)
  phase label := affineCoefficientPhase (data.phaseTerms label)
  exact := by
    intro label assignment
    rw [data.exact]
    rw [affineCoefficientRawExponent_eq, fourthPhase_add ι hι]
    simp only [mul_assoc]

end SymPlGH.Bridge
