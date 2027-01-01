module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryConstraint
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftCount
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightReadout

/-! Exact public mixed CSP dimensions of the planar physical output. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The reverse incidence of the final code of the mixed physical construction has the same
    variable count and the same number of constraints as the checked raw code. -/
theorem caiFuMixedPhysical_publicDimensions
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
    let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let hcount := caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound
    let finalCode := actualCanonicalMixedRightMajor Q table
      actualWide scalar hscalar htableWide source selected hcount
    let writer := (caiFuMixedRawCheckedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
      actualWide.toOpenCSPWitness).val
    (caiFuReverseIncidence finalCode.toNumeric).variableCount =
      writer.variableCount ∧
    (caiFuReverseIncidence finalCode.toNumeric).constraints.length =
      writer.constraints.length := by
  dsimp only
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
  let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let finalCode := actualCanonicalMixedRightMajor Q table
    actualWide scalar hscalar htableWide source selected hcount
  let writer := (caiFuMixedRawCheckedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    actualWide.toOpenCSPWitness).val
  constructor
  · simp only [caiFuReverseIncidence, RawCode.toNumeric,
      List.length_map]
    have hpadded := caiFuMixedPhysical_paddedLeftCount
      P table input gadgetBound actual scalar hscalar htable
    have hwriter := caiFuMixedRawCheckedCode_variableCount_eq_canonical
      P table ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
      actualWide.toOpenCSPWitness
    calc
      finalCode.left.length =
          (actualWide.padCopiedCircles selected
            (actualCanonicalFinalRaw Q table actualWide scalar
              hscalar htableWide source)).left.length := by
            let padded := actualCanonicalPaddedRaw Q table actualWide
              scalar hscalar htableWide source selected
            let candidate := actualCanonicalMixedCandidate Q table actualWide
              scalar hscalar htableWide source selected hcount
            calc
              finalCode.left.length = candidate.left.length := by
                change (candidate.renameEdges _).left.length = _
                rw [RawCode.renameEdges_left]
                exact List.length_map _
              _ = padded.left.length := by
                change (padded.permuteWholeRows _ _).left.length = _
                exact padded.permuteWholeRows_left_length _ _
              _ = _ := rfl
      _ = (openCSPSubstitutionRawCode selected
          actualWide.toOpenCSPWitness).variableCount := hpadded
      _ = writer.variableCount := hwriter.symm
  · simp only [caiFuReverseIncidence, RawCode.toNumeric,
      List.length_map]
    have hfinal := actualCanonicalFinalRight_length Q table actualWide
      scalar hscalar htableWide source
    have hordinary := caiFuMixedForwardCopyShared_ordinaryCount
      P table input gadgetBound
    have hselected := caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound
    have hgenerated := caiFuMixedRaw_generated_eq_checked P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
      actualWide.toOpenCSPWitness
    calc
      finalCode.right.length =
          (actualCanonicalFinalRaw Q table actualWide scalar hscalar
            htableWide source).right.length := by
              let padded := actualCanonicalPaddedRaw Q table actualWide
                scalar hscalar htableWide source selected
              let candidate := actualCanonicalMixedCandidate Q table actualWide
                scalar hscalar htableWide source selected hcount
              calc
                finalCode.right.length = candidate.right.length := by
                  change (candidate.renameEdges _).right.length = _
                  rw [RawCode.renameEdges_right]
                  exact List.length_map _
                _ = padded.right.length := by
                  change (padded.permuteWholeRows _ _).right.length = _
                  exact padded.permuteWholeRows_right_length _ _
                _ = _ := rfl
      _ = Fintype.card (CanonicalBaseRightIndex Q
          [caiFuActualTernarySignature table] source) +
          foreignVertexCount Q.palette
            (canonicalExtendedHost Q []
              [caiFuActualTernarySignature table] source).code *
            Fintype.card actualWide.toOpenCSPWitness.Constraint := hfinal
      _ = writer.constraints.length := by
        rw [hordinary, hselected]
        change caiFuMixedOrdinaryRightCount P input.val.1 +
          selected.val.constraints.length *
            Fintype.card actualWide.toOpenCSPWitness.Constraint =
          (rawMixedOpenCSPCode P.palette.right.length
            actualWide.toOpenCSPWitness input.val.1).constraints.length
        rw [rawMixedOpenCSPCode_constraints, List.length_append]
        have hgeneratedLength := congrArg List.length hgenerated
        simp only [caiFuMixedPlanarSourceCheckedProgram_run_val]
          at hgeneratedLength
        have hgeneratedCount :
            (rawOpenCSPConstraints actualWide.toOpenCSPWitness
              input.val.1.variableCount
              (input.val.1.constraints.filter
                (fun item => item.label = P.palette.right.length))).length =
              selected.val.constraints.length *
                Fintype.card actualWide.toOpenCSPWitness.Constraint := by
          calc
            _ = (openCSPSubstitutionRawCode selected
                actualWide.toOpenCSPWitness).constraints.length :=
                  hgeneratedLength
            _ = _ := by
              simp [openCSPSubstitutionConstraintCount]
        simpa only [caiFuMixedOrdinaryRightCount,
          hgeneratedCount]

end SymPlGH.Bridge
