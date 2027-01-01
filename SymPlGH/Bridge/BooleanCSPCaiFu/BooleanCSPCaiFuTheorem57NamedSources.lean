module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralAffineLanguage
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57TransformedHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57NonplanarHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDouble
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct

/-!
# Named right sources for the parity hardness theorem

The named corollas have exactly the ordered tables of their source
labels. Class failure at the original roster therefore provides the
actual parity nonmatchgate and parity nonaffine witnesses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport binaryOneCount)

/-- The named corolla reads the exact supplied ordered table. -/
theorem caiFuNamedRightBoundary_value_of_lookup (P : Presentation 2)
    (label : Fin P.palette.right.length) (sig : SymPlGH.Statement.Signature P.K 2)
    (lookup : P.palette.right.get label = sig) :
    (caiFuActualRightSourceBoundary P.palette label sig.arity
      (congrArg SymPlGH.Statement.Signature.arity lookup)).sourceValue = sig.table := by
  subst sig
  rw [caiFuActualRightSourceBoundary_value]
  rfl

private theorem rightCorolla_table (P : Presentation 2) (label : Fin P.palette.right.length) :
    (caiFuActualRightSourceBoundary P.palette label (P.palette.right.get label).arity rfl).sourceValue =
      (P.palette.right.get label).table :=
  caiFuNamedRightBoundary_value_of_lookup P label _ rfl

/-- An actual even nonzero-vacuum obstruction and any named
outside-affine parity row suffice for the four physical alternatives. -/
theorem caiFuTheorem57_evenVacuum_structuredHard_of_namedNonaffine
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (n : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin n => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (label : Fin P.palette.right.length) (parity : Fin 2)
    (supported : let row := P.palette.right.get label; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → row.table word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I ((P.palette.right.get label).map (presentationComplexEmbedding P))) :
    CaiFuStructuredPlanarHard P := by
  let f := P.palette.right.get label
  let right := caiFuActualRightSourceBoundary P.palette label f.arity rfl
  have value : right.sourceValue = f.table := rightCorolla_table P label
  have complex : caiFuComplexBoundarySignature P right = f.map (presentationComplexEmbedding P) :=
    congrArg (fun table => (⟨f.arity, table⟩ : SymPlGH.Statement.Signature ℂ 2))
      (funext fun word => congrArg (presentationComplexEmbedding P) (congrFun value word))
  have supportedRight (word : Fin f.arity → Fin 2) (bad : booleanHammingWeight word % 2 ≠ parity.val) :
      right.sourceValue word = 0 := (congrFun value word).trans (supported word bad)
  exact caiFuTheorem57_evenVacuum_structuredHard_of_transformedCSP P pin binary ternary
    n source even vacuum outside f.arity right parity supportedRight
    (fun inside => outsideAffine (complex ▸ inside))
    (caiFuNamedParityNonaffine_transformedCSP_structuredHard P label parity supported outsideAffine)

end SymPlGH.Bridge
