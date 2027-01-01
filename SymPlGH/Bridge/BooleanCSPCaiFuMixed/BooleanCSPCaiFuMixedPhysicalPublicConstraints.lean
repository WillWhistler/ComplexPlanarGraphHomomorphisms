module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPublicLength
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryPerm
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedConstraint
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightReadout

/-! Exact rowwise equality of the physical mixed substitution and checked CSP writer. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- At every position given by the final row permutation, the reverse incidence of the final
    right-major code has the same constraint as the raw checked code written by the substitution. -/
theorem caiFuMixedPhysical_publicConstraintAt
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
    let family := caiFuActualTernaryPhysicalFamily Q table
      actualWide scalar hscalar htableWide
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let hcount := caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound
    let finalCode := actualCanonicalMixedRightMajor Q table
      actualWide scalar hscalar htableWide source selected hcount
    let writer := (caiFuMixedRawCheckedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
      actualWide.toOpenCSPWitness).val
    ∀ row : Fin (actualCanonicalFinalRaw Q table actualWide scalar
      hscalar htableWide source).right.length,
      (caiFuReverseIncidence finalCode.toNumeric).constraints[
        (actualCanonicalFinalRightPerm Q table actualWide scalar hscalar
          htableWide source row).val]? =
      writer.constraints[
        (actualCanonicalFinalRightPerm Q table actualWide scalar hscalar
          htableWide source row).val]? := by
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
  let family := caiFuActualTernaryPhysicalFamily Q table
    actualWide scalar hscalar htableWide
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let finalCode := actualCanonicalMixedRightMajor Q table
    actualWide scalar hscalar htableWide source selected hcount
  let writer := (caiFuMixedRawCheckedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    actualWide.toOpenCSPWitness).val
  let roster := canonicalFinalRightRowEquiv Q
    [caiFuActualTernarySignature table] source family
  let perm := actualCanonicalFinalRightPerm Q table actualWide scalar
    hscalar htableWide source
  intro row
  let position := roster.symm row
  have hrow : roster position = row := roster.apply_symm_apply row
  cases hposition : position with
  | inl index =>
      obtain ⟨occurrence, hoccurrence, hsourceLabel, _⟩ :=
        caiFuMixedForwardCopyShared_ordinarySourceFields
          P table input gadgetBound index.1
      have hordinary : (input.val.1.constraintAt occurrence).label <
          P.palette.right.length := by
        change (input.val.1.constraints.get occurrence).label < _
        rw [← hsourceLabel]
        exact index.2
      obtain ⟨index', hindex', hfixed, hwriter⟩ :=
        caiFuMixedPhysical_ordinaryRightAt P table input gadgetBound
          actual scalar hscalar htable occurrence hordinary
      obtain ⟨occurrence', hoccurrence', newRight,
          hnewRight, hphysical⟩ :=
        caiFuMixedPhysical_ordinaryConstraintExact P table input
          gadgetBound actual scalar hscalar htable index.1 index.2
      have hoccEq : occurrence' = occurrence :=
        Fin.ext (hoccurrence'.trans hoccurrence.symm)
      have hindexEq : index' = index := by
        apply Subtype.ext
        apply Fin.ext
        exact hindex'.trans hoccurrence
      have hroster : roster (.inl index) = row :=
        (congrArg roster hposition.symm).trans hrow
      have hpermed : (perm (roster (.inl index))).val =
          (perm row).val := congrArg (fun r => (perm r).val) hroster
      have hpos : newRight.val = (perm row).val := by
        change newRight.val = (perm (roster (.inl index))).val at hnewRight
        exact hnewRight.trans hpermed
      have hwriter' : writer.constraints[(perm row).val]? =
          some (input.val.1.constraints.get occurrence) := by
        change writer.constraints[(perm (roster (.inl index'))).val]? =
          some (input.val.1.constraintAt occurrence) at hwriter
        have hroster' : roster (.inl index') = row :=
          (congrArg (fun i => roster (.inl i)) hindexEq).trans hroster
        have hpermed' : (perm (roster (.inl index'))).val =
            (perm row).val :=
          congrArg (fun r => (perm r).val) hroster'
        have hwriter'' : writer.constraints[(perm (roster (.inl index'))).val]? =
            some (input.val.1.constraints.get occurrence) := by
          simpa only [RawInstance.constraintAt, Encoding.Table.entry,
            List.get_eq_getElem] using hwriter
        exact (congrArg (fun i => writer.constraints[i]?) hpermed').symm.trans
          hwriter''
      calc
        (caiFuReverseIncidence finalCode.toNumeric).constraints[
          (perm row).val]? =
          (caiFuReverseIncidence finalCode.toNumeric).constraints[
            newRight.val]? := by rw [hpos]
        _ = some (input.val.1.constraints.get occurrence) := by
          simpa only [hoccEq] using hphysical
        _ = writer.constraints[(perm row).val]? := hwriter'.symm
  | inr origin =>
      obtain ⟨newRight, hnewRight, hphysical⟩ :=
        caiFuMixedPhysical_generatedConstraintExact P table input
          gadgetBound actual scalar hscalar htable origin
      have hwriter :=
        (caiFuMixedPhysical_generatedRightReadout P table input
          gadgetBound actual scalar hscalar htable origin).1
      have hroster : roster (.inr origin) = row :=
        (congrArg roster hposition.symm).trans hrow
      have hpermed : (perm (roster (.inr origin))).val =
          (perm row).val := congrArg (fun r => (perm r).val) hroster
      have hpos : newRight.val = (perm row).val := by
        change newRight.val = (perm (roster (.inr origin))).val at hnewRight
        exact hnewRight.trans hpermed
      calc
        (caiFuReverseIncidence finalCode.toNumeric).constraints[
          (perm row).val]? =
          (caiFuReverseIncidence finalCode.toNumeric).constraints[
            newRight.val]? := by rw [hpos]
        _ = some (openCSPSubstitutionConstraint selected
          actualWide.toOpenCSPWitness
          (Fin.cast hcount origin.1.ordinal)
          (actualOriginConstraintProdEquiv Q table actualWide scalar
            hscalar htableWide host origin).2) := hphysical
        _ = writer.constraints[(perm row).val]? := by
          change writer.constraints[(perm (roster (.inr origin))).val]? =
            some (openCSPSubstitutionConstraint selected
              actualWide.toOpenCSPWitness
              (Fin.cast hcount origin.1.ordinal)
              (actualOriginConstraintProdEquiv Q table actualWide scalar
                hscalar htableWide host origin).2) at hwriter
          exact hwriter.symm.trans
            (congrArg (fun i => writer.constraints[i]?) hpermed)

/-- The physical reverse-incidence output is literally the checked
mixed CSP writer, including variable count and every ordered row. -/
theorem caiFuMixedPhysical_publicRawExact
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
    (caiFuReverseIncidence finalCode.toNumeric) =
      (caiFuMixedRawCheckedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        actualWide.toOpenCSPWitness).val := by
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
  let raw := actualCanonicalFinalRaw Q table actualWide scalar
    hscalar htableWide source
  let writer := (caiFuMixedRawCheckedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    actualWide.toOpenCSPWitness).val
  let reverse := caiFuReverseIncidence finalCode.toNumeric
  have hdim := caiFuMixedPhysical_publicDimensions P table input
    gadgetBound actual scalar hscalar htable
  have hfinal : finalCode.right.length = raw.right.length := by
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
      _ = raw.right.length := rfl
  have hreverse : reverse.constraints.length = finalCode.right.length := by
    simp [reverse, caiFuReverseIncidence, RawCode.toNumeric]
  apply RawInstance.ext reverse writer hdim.1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < reverse.constraints.length
  swap
  · have hj : ¬ i < writer.constraints.length := by
      rw [← hdim.2]
      exact hi
    simp [List.getElem?_eq_none, hi, hj]
  let finalRow : Fin finalCode.right.length :=
    ⟨i, by rw [← hreverse]; exact hi⟩
  let oldRow : Fin raw.right.length := Fin.cast hfinal finalRow
  let perm := actualCanonicalFinalRightPerm Q table actualWide scalar
    hscalar htableWide source
  have hpoint := caiFuMixedPhysical_publicConstraintAt P table input
    gadgetBound actual scalar hscalar htable (perm.symm oldRow)
  have hposition : (perm (perm.symm oldRow)).val = i := by
    calc
      (perm (perm.symm oldRow)).val = oldRow.val :=
        congrArg Fin.val (perm.apply_symm_apply oldRow)
      _ = i := rfl
  have hpoint' : reverse.constraints[i]? = writer.constraints[i]? := by
    change reverse.constraints[(perm (perm.symm oldRow)).val]? =
      writer.constraints[(perm (perm.symm oldRow)).val]? at hpoint
    simpa only [hposition] using hpoint
  exact hpoint'

end SymPlGH.Bridge
