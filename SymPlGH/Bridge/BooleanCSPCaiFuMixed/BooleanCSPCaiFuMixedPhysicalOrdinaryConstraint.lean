module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedOrdinaryRowFields
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRowExact

/-!
# Exact ordinary mixed constraints after physical substitution

A retained original-language right vertex has the same label and port
count, and every ordered port recovers its original source variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Every source right row with a base label has, in the reverse incidence of the final right-major
    code at its permuted position, exactly the input constraint at the same index. -/
theorem caiFuMixedPhysical_ordinaryConstraintExact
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
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let hcount := caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound
    let finalCode := actualCanonicalMixedRightMajor Q table
      actualWide scalar hscalar htableWide source selected hcount
    ∀ index : Fin source.val.right.length,
      (hbase : (source.val.right.get index).label < Q.palette.right.length) →
      ∃ occurrence : Fin input.val.1.constraints.length,
        occurrence.val = index.val ∧
        ∃ newRight : Fin finalCode.right.length,
          newRight.val =
            (actualCanonicalFinalRightPerm Q table actualWide scalar
              hscalar htableWide source
              (canonicalFinalRightRowEquiv Q
                [caiFuActualTernarySignature table] source family
                (.inl ⟨index, hbase⟩))).val ∧
          (caiFuReverseIncidence finalCode.toNumeric).constraints[
            newRight.val]? = some (input.val.1.constraints.get occurrence) := by
  dsimp only
  intro index hbase
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table]) extended gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input gadgetBound
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table]) extended gadgetBound
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
  let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
  let family := caiFuActualTernaryPhysicalFamily Q table
    actualWide scalar hscalar htableWide
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let finalCode := actualCanonicalMixedRightMajor Q table actualWide
    scalar hscalar htableWide source selected hcount
  obtain ⟨occurrence, hoccurrence, hsourceLabel, hsourceArity⟩ :=
    caiFuMixedForwardCopyShared_ordinarySourceFields
      P table input gadgetBound index
  obtain ⟨newRight, hnewRight, hlabel, hlen⟩ :=
    actualCanonicalMixedRightMajor_ordinaryFields Q table actualWide
      scalar hscalar htableWide source selected hcount ⟨index, hbase⟩
  refine ⟨occurrence, hoccurrence, newRight, hnewRight, ?_⟩
  apply caiFuReverseConstraint_eq_of_physicalScopeAt
    finalCode newRight (input.val.1.constraints.get occurrence)
    (hlabel.trans hsourceLabel) (hlen.trans hsourceArity)
  intro port
  let storedPort : Fin (source.val.right.get index).ports.length :=
    ⟨port.val, by rw [hsourceArity]; exact port.isLt⟩
  obtain ⟨otherRight, hotherRight, otherPort, hotherPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_ordinaryScopeAt Q table actualWide
      scalar hscalar htableWide source selected hcount index hbase storedPort
  have hsameRight : otherRight = newRight :=
    Fin.ext (hotherRight.trans hnewRight.symm)
  obtain ⟨otherOccurrence, hotherOccurrence, sourcePort,
      hsourcePort, hsourceValue⟩ :=
    caiFuMixedForwardCopyShared_rightPort_sourceVariable
      P table input gadgetBound ⟨index, storedPort⟩
  have hsameOccurrence : otherOccurrence = occurrence :=
    Fin.ext (hotherOccurrence.trans hoccurrence.symm)
  have hsameValue :
      (input.val.1.constraints.get occurrence).scope[port.val]? =
        some ((sidePortEquiv source.val.left source.property.1.2.2.1).symm
          (edgeAt source.val.right ⟨index, storedPort⟩)).1.val := by
    have hsource' :
        (input.val.1.constraints.get otherOccurrence).scope[sourcePort.val]? =
          some ((sidePortEquiv source.val.left source.property.1.2.2.1).symm
            (edgeAt source.val.right ⟨index, storedPort⟩)).1.val := by
      rw [List.getElem?_eq_getElem sourcePort.isLt]
      exact congrArg some hsourceValue
    simpa only [hsameOccurrence, hsourcePort] using hsource'
  have hscope' :
      ((caiFuReverseIncidence finalCode.toNumeric).constraints[
        newRight.val]?.map fun row => row.scope[port.val]?) =
          some (some ((sidePortEquiv source.val.left
            source.property.1.2.2.1).symm
              (edgeAt source.val.right ⟨index, storedPort⟩)).1.val) := by
    change ((caiFuReverseIncidence finalCode.toNumeric).constraints[
      otherRight.val]?.map fun row => row.scope[otherPort.val]?) = _ at hscope
    simpa only [hsameRight, hotherPort] using hscope
  calc
    ((caiFuReverseIncidence finalCode.toNumeric).constraints[
      newRight.val]?.map fun row => row.scope[port.val]?) =
        some (some ((sidePortEquiv source.val.left
          source.property.1.2.2.1).symm
            (edgeAt source.val.right ⟨index, storedPort⟩)).1.val) := hscope'
    _ = some (some (input.val.1.constraints.get occurrence).scope[port.val]) := by
      simp only [List.getElem?_eq_getElem port.isLt,
        Option.some.injEq] at hsameValue
      exact congrArg (fun value => some (some value)) hsameValue.symm

end SymPlGH.Bridge
