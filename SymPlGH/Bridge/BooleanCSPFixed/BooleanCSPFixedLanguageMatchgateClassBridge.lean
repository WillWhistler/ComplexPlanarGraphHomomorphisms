module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageCheckedAlgorithms

/-!
# General-arity fixed-language matchgate chart bridge

The physical Boolean CSP compiler chooses an actual right-palette
signature for every fixed language symbol and proves its complete
ordered table equation. This module transfers bordered-matchgate
charts between those selected physical signatures and the semantic
language symbols after one common holographic basis change. It then
assembles a whole-palette chart from per-symbol charts and charts for
the remaining physical labels, feeding the
planar-incidence evaluator. No general Cai–Fu classification or
recognition algorithm is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Matrix

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Read one fixed CSP symbol as an ordered ordinary Holant
signature, without changing its arity or table. -/
def fixedLanguageSymbolSignature
    (label : Fin language.signatureCount) :
    SymPlGH.Statement.Signature P.K 2 where
  arity := language.arity label
  table := language.signature label

/-- The selected right label retains its numeric index after a
whole-palette holographic change. -/
noncomputable def fixedLanguageTransformedRightLabel
    (resource : BooleanCSPFixedLanguageRightResource
      language P.palette)
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (label : Fin language.signatureCount) :
    Fin (SymPlGH.Problem.Holographic.presentation P A).palette.right.length :=
  ⟨(resource.constraintLabel label).val, by
    simp [SymPlGH.Problem.Holographic.presentation,
      SymPlGH.Problem.Holographic.palette]⟩

/-- Its transformed palette table is the right signature transform
used in the exact semantic equation above. -/
theorem fixedLanguageTransformedRightLabel_get
    (resource : BooleanCSPFixedLanguageRightResource
      language P.palette)
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (label : Fin language.signatureCount) :
    (SymPlGH.Problem.Holographic.presentation P A).palette.right.get
      (fixedLanguageTransformedRightLabel P language resource A label) =
    SymPlGH.Problem.Holographic.rightSignature A
      (P.palette.right.get (resource.constraintLabel label)) := by
  simp [fixedLanguageTransformedRightLabel,
    SymPlGH.Problem.Holographic.presentation,
    SymPlGH.Problem.Holographic.palette]

/-- Source-facing chart data. Every semantic language symbol is
assigned a chart at its selected physical right label; the other
labels include the fixed copy and marker resources. The left charts
cover those same physical resources. All charts share the one basis
change `A` and its ordered-port convention. -/
structure FixedLanguageSelectedMatchgateCharts
    (resource : BooleanCSPFixedLanguageRightResource
      language P.palette)
    (A : Matrix (Fin 2) (Fin 2) P.K) where
  left : ∀ i : Fin
      (SymPlGH.Problem.Holographic.presentation P A).palette.left.length,
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      ((SymPlGH.Problem.Holographic.presentation P A).palette.left.get i)
  selected : ∀ label : Fin language.signatureCount,
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      ((SymPlGH.Problem.Holographic.presentation P A).palette.right.get
        (fixedLanguageTransformedRightLabel P language resource A label))
  other : ∀ i : Fin
      (SymPlGH.Problem.Holographic.presentation P A).palette.right.length,
    (∀ label : Fin language.signatureCount,
      fixedLanguageTransformedRightLabel P language resource A label ≠ i) →
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      ((SymPlGH.Problem.Holographic.presentation P A).palette.right.get i)

/-- A source-facing class witness: after one common basis change,
each semantic language symbol has an ordered bordered-Pfaffian chart.
The remaining fields certify the actual left and right palette
resources consumed by the fixed-language incidence compiler. -/
structure FixedLanguageSemanticMatchgateCharts
    (resource : BooleanCSPFixedLanguageRightResource
      language P.palette)
    (A : Matrix (Fin 2) (Fin 2) P.K) where
  left : ∀ i : Fin
      (SymPlGH.Problem.Holographic.presentation P A).palette.left.length,
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      ((SymPlGH.Problem.Holographic.presentation P A).palette.left.get i)
  symbol : ∀ label : Fin language.signatureCount,
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      (SymPlGH.Problem.Holographic.rightSignature A
        (fixedLanguageSymbolSignature P language label))
  other : ∀ i : Fin
      (SymPlGH.Problem.Holographic.presentation P A).palette.right.length,
    (∀ label : Fin language.signatureCount,
      fixedLanguageTransformedRightLabel P language resource A label ≠ i) →
    OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation P A)
      ((SymPlGH.Problem.Holographic.presentation P A).palette.right.get i)

end SymPlGH.Bridge
