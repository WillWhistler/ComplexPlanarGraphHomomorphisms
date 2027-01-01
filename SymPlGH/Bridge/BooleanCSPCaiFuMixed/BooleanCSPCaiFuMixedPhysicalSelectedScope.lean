module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedScopeValues
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalForeignOrdinal
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginInverseRoster

/-!
# Selected mixed scope at a physical insertion origin

The physical insertion scanner and the checked mixed CSP writer select
the same exceptional constraint occurrence. This retains the whole
ordered scope, including repeated variables, while the writer resets
the exceptional label to zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The generic OpenCSP writer retains the exact checked source scope
value at a boundary variable, at the same ordered port. -/
theorem openCSPSubstitutionVariable_boundary_scopeAt
    {F : Type*} [Field F] {d : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance (fixedTableFamily 3))
    (W : OpenCSPWitness L 3)
    (occ : Fin source.val.constraints.length)
    (boundary : Fin 3) :
    (source.val.constraints.get occ).scope[boundary.val]? =
      some ((openCSPSubstitutionVariable source W occ
        (Sum.inl boundary)).val) := by
  have hscope := source.val.constraintAt_scope_eq_ofFn_variableAt
    source.property occ
  change (source.val.constraints.get occ).scope =
    List.ofFn (fun port =>
      (source.val.variableAt source.property occ port).val) at hscope
  rw [hscope]
  simp [openCSPSubstitutionVariable]
  refine ⟨?_, rfl⟩
  change boundary.val < 3
  exact boundary.isLt

/-- The selected rows of the extended physical code have the original scopes. -/
theorem caiFuMixedPhysical_origin_selectedRow_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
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
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    ∀ origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family,
      let occ := Fin.cast
        (caiFuMixedForwardCopyShared_selectedCount
          P table input gadgetBound) origin.1.ordinal
      let hrows : source.val.right.length =
          input.val.1.constraints.length := by
            have hlabels : source.val.right.map Row.label =
                input.val.1.constraints.map RawConstraint.label := by
              simpa only [source,
                caiFuMixedForwardCopySharedPlaneInput_val] using
                  caiFuMixedForwardCopy_rightLabels P table input
            have h := congrArg List.length hlabels
            simpa only [List.length_map] using h
      selected.val.constraints.get occ =
        {input.val.1.constraints.get
          (Fin.cast hrows
            (origin.1.canonicalSourceRightIndex Q
              [caiFuActualTernarySignature table] source family))
          with label := 0} := by
  dsimp only
  intro origin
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
      (fun _ : Fin 3 => false) :=
    actual.widenCaiFuCopyBound hle
  let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
    caiFuMixedSharedActual_sourceValue P table input
      gadgetBound actual scalar htable
  let family := caiFuActualTernaryPhysicalFamily
    Q table actualWide scalar hscalar htableWide
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let occ := Fin.cast hcount origin.1.ordinal
  let hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label := by
    simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightLabels P table input
  let hrows : source.val.right.length =
      input.val.1.constraints.length := by
    have h := congrArg List.length hlabels
    simpa only [List.length_map] using h
  obtain ⟨selectedIndex, hdepth, hrow⟩ :=
    caiFuMixed_origin_selectedConstraint P Q table
      (caiFuActualTernarySignature table) input source
      hlabels rfl (caiFuMixed_constraint_label_lt_succ
        P table input) family origin.1
  have hindex : selectedIndex = occ := by
    apply Fin.ext
    exact hdepth.trans rfl
  subst selectedIndex
  exact hrow

/-- Every ordered selected scope entry is the same source occurrence
entry, including when a variable occurs several times in that row. -/
theorem caiFuMixedPhysical_origin_selectedScopeAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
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
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    ∀ origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family,
      let occ := Fin.cast
        (caiFuMixedForwardCopyShared_selectedCount
          P table input gadgetBound) origin.1.ordinal
      let hrows : source.val.right.length =
          input.val.1.constraints.length := by
            have hlabels : source.val.right.map Row.label =
                input.val.1.constraints.map RawConstraint.label := by
              simpa only [source,
                caiFuMixedForwardCopySharedPlaneInput_val] using
                  caiFuMixedForwardCopy_rightLabels P table input
            have h := congrArg List.length hlabels
            simpa only [List.length_map] using h
      ∀ port : ℕ,
        (selected.val.constraints.get occ).scope[port]? =
          (((input.val.1.constraints.get
            (Fin.cast hrows
              (origin.1.canonicalSourceRightIndex Q
                [caiFuActualTernarySignature table] source family))).scope))[port]? := by
  dsimp only
  intro origin port
  have hrow := caiFuMixedPhysical_origin_selectedRow_exact
    P table input gadgetBound actual scalar hscalar htable origin
  have h := congrArg (fun row : RawConstraint => row.scope[port]?) hrow
  simpa only using h

/-- The generated writer's boundary-variable number is the literal
ordered variable in the original exceptional occurrence. -/
theorem caiFuMixedPhysical_boundaryWriterVariable
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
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
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    ∀ (origin : CanonicalTrueInsertedOrigin Q
        [caiFuActualTernarySignature table] source family)
      (boundary : Fin 3),
      let occ := Fin.cast
        (caiFuMixedForwardCopyShared_selectedCount
          P table input gadgetBound) origin.1.ordinal
      let hrows : source.val.right.length =
          input.val.1.constraints.length := by
            have hlabels : source.val.right.map Row.label =
                input.val.1.constraints.map RawConstraint.label := by
              simpa only [source,
                caiFuMixedForwardCopySharedPlaneInput_val] using
                  caiFuMixedForwardCopy_rightLabels P table input
            have h := congrArg List.length hlabels
            simpa only [List.length_map] using h
      (((input.val.1.constraints.get
        (Fin.cast hrows
          (origin.1.canonicalSourceRightIndex Q
            [caiFuActualTernarySignature table] source family))).scope
        )[boundary.val]?) =
        some ((openCSPSubstitutionVariable selected
          actualWide.toOpenCSPWitness occ
          (Sum.inl boundary)).val) := by
  dsimp only
  intro origin boundary
  have hselected := caiFuMixedPhysical_origin_selectedScopeAt
    P table input gadgetBound actual scalar hscalar htable
    origin boundary.val
  have hwriter := openCSPSubstitutionVariable_boundary_scopeAt
    (caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input))
    ((actual.widenCaiFuCopyBound
      (caiFuForwardCopySharedBound_gadget_le
        (P.extend [] [caiFuActualTernarySignature table])
        ((caiFuMixedExtendedSourceCastProgram P table).run input)
        gadgetBound)).toOpenCSPWitness)
    (Fin.cast (caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound) origin.1.ordinal) boundary
  exact hselected.symm.trans hwriter

end SymPlGH.Bridge
