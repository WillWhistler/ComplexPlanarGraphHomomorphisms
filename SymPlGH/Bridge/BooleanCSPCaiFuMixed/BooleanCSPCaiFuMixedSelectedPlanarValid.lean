module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedRotationAccepted
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafPlane

/-!
# Certified planar target from selective exceptional leaves

The geometric and source-paid checks are unconditional. A fixed
target language only needs to certify that its chosen replacement
ternary and unary labels have the printed arities and scope bounds.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The literal selected-leaf output is a certified encoded planar
CSP source for any target language validating its fixed numeric rows. -/
theorem caiFuMixedSelectedLeafCode_valid_of_wellFormed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (targetLanguage : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ)
    (hwell : (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1).WellFormed
        targetLanguage.toIndexedArityFamily) :
    RawPlanarIncidenceValid P targetLanguage
      (caiFuMixedSelectedRawRewrite P.palette.right.length
          replacementLabel unaryLabels input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length) := by
  let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
    P.palette.right.length
  have hinc := caiFuMixedSelectedLeafCode_sourceIncidence
    P table input
  have hzero := caiFuMixedSelectedLeafCode_sourceZeroLabels
    P table input
  exact rawPlanarIncidenceValid_of_rightMajor P targetLanguage
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1)
    hwell target hinc.1 hinc.2.1 hzero.1 hzero.2
    hinc.2.2
    (caiFuMixedSelected_sourceRightPortLengths P table input
      replacementLabel unaryLabels)
    (caiFuMixedSelectedLeafCode_rotationAccepted
      P table input replacementLabel unaryLabels)
    (caiFuMixedSelectedLeafCode_sourceIsPlane P table input)

end SymPlGH.Bridge
