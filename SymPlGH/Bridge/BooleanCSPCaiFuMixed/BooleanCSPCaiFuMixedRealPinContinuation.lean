module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinFourthRootHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinProjectiveLiteralHost
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEQcBoundTransport

/-!
# The real mixed-parity unary leaves one equality adjunction

Use the original pin as the last named right row of the one-pin
host. After the projective exit, pay the pin in the bounded
parity basis. The original incidence oracle still has the one
right equality row, which can then be removed without a degree bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- A real unary makes the equality-extended raw problem hard. -/
theorem caiFuMixedRealUnary_equalityExtended_rawHard
    (P : Presentation 2) (bound : ℕ) (colour : Fin 2)
    (unary : PaletteFormalBoundary (caiFuFixedParityPresentation P P.palette.right bound).palette
      (fun _ : Fin 1 => false))
    (scalar : P.K) (scalarNe : scalar ≠ 0)
    (read : ∀ bit : Fin 2, unary.sourceValue ![bit] =
      scalar * (if bit = 0 then 1 else if colour = 0 then 1 else -1))
    (notProduct : ¬ FixedLanguageProductType P (languageOfList P.palette.right))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    let R := P.extend [] [caiFuRightEqualitySignature]
    FixedLanguageRawPlanarIncidenceCSPTuringHard R (languageOfList R.palette.right) := by
  let equal := (caiFuRightEqualitySignature : SymPlGH.Statement.Signature P.K 2)
  let R := P.extend [] [equal]
  let pin := (caiFuRightUnitPinSignature colour : SymPlGH.Statement.Signature P.K 2)
  let S := R.extend [] [pin]
  obtain ⟨rowBound, wide, terminal⟩ := caiFuLiteralPinEquality_exists_projectiveTerminal P colour notAffine
  obtain ⟨index, size, nonproduct⟩ := caiFuNamedNonproduct_of_languageNotProduct P notProduct
  obtain ⟨rLabel, rSize, rBad⟩ := caiFuNamedNonproduct_after_rightExtension P [equal] index size nonproduct
  obtain ⟨sLabel, sSize, sBad⟩ := caiFuNamedNonproduct_after_rightExtension R [pin] rLabel rSize rBad
  obtain ⟨sourceArity, badSource, outside⟩ := caiFuHadamardNonaffine_exists_actualRight P rowBound notAffine
  obtain ⟨rSource, rOutside⟩ := caiFuBoundedHadamardEQc_extend_nonaffineRight P rowBound [equal] badSource outside
  obtain ⟨sSource, sOutside⟩ := caiFuBoundedHadamardEQc_extend_nonaffineRight R rowBound [pin] rSource rOutside
  let probe := (caiFuHadamardAppendedRightResource R rowBound pin).boundary
  let probeScale := (2 : P.K)⁻¹
  let probeWeight := if colour = 0 then (1 : P.K) else -1
  obtain ⟨probeNe, probeRoot, probeRead⟩ := caiFuHadamardAppendedPin_rightProjective R rowBound colour
  have copyHard : CaiFuStructuredPlanarHard (caiFuBoundedCopyPresentation S rowBound) :=
    caiFuOnePinProjective_copyHard S rowBound wide sLabel sSize sBad terminal
      sSource sOutside probe probeScale probeWeight probeNe probeRoot probeRead
  let target := max bound rowBound
  let widen := caiFuBoundedCopyWidenFiniteQuery S (le_max_right bound rowBound)
  have widenedHard : CaiFuStructuredPlanarHard (caiFuBoundedCopyPresentation S target) :=
    copyHard.of_finite_query widen
  have transformed : CaiFuStructuredPlanarHard
      (caiFuFixedTransformedCopyPresentation R (R.palette.right ++ [caiFuRightUnitPinSignature colour]) target) :=
    widenedHard.of_finite_query (caiFuHadamardPlaneForwardFiniteQuery (caiFuBoundedCopyPresentation S target))
  let actual := unary.widenCaiFuEQcBound (le_max_left bound rowBound)
  obtain ⟨actualExtended, extendedRead⟩ := caiFuBoundedHadamardEQc_extend_actual_rightTable P target [equal] actual
  have actualRead (bit : Fin 2) : actualExtended.sourceValue ![bit] =
      scalar * (if bit = 0 then (1 : P.K) else if colour = 0 then 1 else -1) :=
    (congrFun extendedRead ![bit]).trans (read bit)
  have paid := caiFuActualHadamardPin_parityHard_of_transformedCopyHard R target colour actualExtended
    scalar scalarNe actualRead transformed
  exact caiFuBoundedHatEQcHard_to_rawIncidenceHard R target paid

end SymPlGH.Bridge
