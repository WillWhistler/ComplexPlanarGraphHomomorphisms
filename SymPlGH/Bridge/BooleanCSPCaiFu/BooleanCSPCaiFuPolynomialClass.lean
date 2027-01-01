module

public import SymPlGH.Core.CaiFuAffinePolynomialPhase
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportTables
public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter

/-!
# The polynomial definition of the fixed Cai–Fu affine class

This module uses the original polynomial form in Cai and Fu,
arXiv:1603.07046, Definition 2.9.  Each fixed Boolean signature has
an affine support system and a mod-four polynomial with arbitrary
constant and unary coefficients and even mixed coefficients.  The
coefficient phase compiler proves the quadratic law required by the
fixed-language evaluator.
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

/-- A fixed-language witness of Cai and Fu's affine class, in the
polynomial form of Definition 2.9.  The row target is the constant
coordinate of an affine support equation over `𝔽₂`. -/
structure FixedLanguageCaiFuPolynomialData (ι : P.K) where
  supportRows : (label : Fin language.signatureCount) → List BoolParityRow
  supportWidth : ∀ label, ∀ row ∈ supportRows label,
    row.1.length = language.arity label
  scalar : Fin language.signatureCount → P.K
  polynomial : (label : Fin language.signatureCount) →
    CaiFuAffinePolynomial (language.arity label)
  exact : ∀ label assignment,
    language.signature label assignment =
      if ∀ row ∈ supportRows label,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (assignment port = 1))
      then scalar label * fourthPhase ι
        ((polynomial label).rawExponent
          (fun port => if assignment port = 1 then 1 else 0))
      else 0

/-- Every fixed Cai–Fu polynomial witness supplies the exact local
tables consumed by the Gaussian evaluator.  The polynomial constant
is multiplied into the fixed scalar. -/
noncomputable def FixedLanguageCaiFuPolynomialData.toSupportPhaseTables
    {ι : P.K} (data : FixedLanguageCaiFuPolynomialData P language ι)
    (hι : ι ^ 2 = -1) :
    FixedLanguageAffineSupportPhaseTables P language ι where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar label := data.scalar label *
    fourthPhase ι (data.polynomial label).constant
  polar label := (data.polynomial label).polar
  phase label := (data.polynomial label).phase
  exact := by
    intro label assignment
    rw [data.exact]
    rw [CaiFuAffinePolynomial.rawExponent_eq,
      fourthPhase_add ι hι]
    simp only [mul_assoc]

end SymPlGH.Bridge
