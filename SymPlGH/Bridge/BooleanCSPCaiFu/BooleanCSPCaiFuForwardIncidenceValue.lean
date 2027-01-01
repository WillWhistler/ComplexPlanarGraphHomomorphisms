module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardIncidencePrinter
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseEQcValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourcePortAlignment

/-!
# Forward incidence value law

The reverse incidence interpreter applied to the forward, right-major
code recovers each original CSP constraint, including its label and
ordered scope. This makes the closed-network Hadamard law an exact
value law for the published forward `#CSP(F)` to `EQᶜ(F̂)` source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

private theorem caiFuForward_reverseScopes
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    input.val.2.right.map (fun row =>
      row.ports.map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge.val
          input.val.2.toNumeric.2.1) =
      input.val.1.constraints.map RawConstraint.scope := by
  let source := input.val.1
  let code := input.val.2
  let R : ℕ → ℕ → Prop := fun value edge =>
    source.scopeOccurrenceRow[edge]? = some value
  have hsource : List.Forall₂ (List.Forall₂ R)
      (source.constraints.map RawConstraint.scope)
      (code.right.map (fun row => row.ports.map Fin.val)) :=
    input.source_port_scope_alignment P (languageOfList P.palette.right)
  have hreadbackPorts (ports : List (Fin code.edgeCount)) :
      List.Forall₂ R
        (ports.map fun edge =>
          ClosedSideLookupUniform.vertexLookup edge.val
            code.toNumeric.2.1)
        (ports.map Fin.val) := by
    induction ports with
    | nil => exact .nil
    | cons edge tail ih =>
        apply List.Forall₂.cons ?_ ih
        exact caiFuForward_ownerScope P input edge
  have hreadback (rows : List (Row code.edgeCount)) :
      List.Forall₂ (List.Forall₂ R)
        (rows.map (fun row => row.ports.map fun edge =>
          ClosedSideLookupUniform.vertexLookup edge.val
            code.toNumeric.2.1))
        (rows.map (fun row => row.ports.map Fin.val)) := by
    induction rows with
    | nil => exact .nil
    | cons row rows ih =>
        exact List.Forall₂.cons (hreadbackPorts row.ports) ih
  have hunique : Relator.LeftUnique R := by
    intro first second edge hfirst hsecond
    exact Option.some.inj (hfirst.symm.trans hsecond)
  exact (List.left_unique_forall₂' hunique.forall₂
    hsource (hreadback code.right)).symm

/-- Reading the forward code back as a CSP gives the original numeric
instance, with every independent right-row label and ordered scope. -/
theorem caiFuForward_reverseIncidence
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    caiFuReverseIncidence
        (caiFuForwardIncidenceCode P input).toNumeric =
      input.val.1 := by
  let source := input.val.1
  let code := input.val.2
  have hcounts := input.rowCounts P (languageOfList P.palette.right)
  have hscope := caiFuForward_reverseScopes P input
  apply RawInstance.ext
  · simpa [caiFuReverseIncidence, caiFuForwardIncidenceCode,
      caiFuIndexedRightRelabel, RawCode.toNumeric] using hcounts.1
  · apply List.ext_getElem
    · simpa [caiFuReverseIncidence, caiFuForwardIncidenceCode,
        caiFuIndexedRightRelabel, RawCode.toNumeric] using hcounts.2
    · intro i hi hj
      let c : Fin source.constraints.length := ⟨i, hj⟩
      have hc : i < code.right.length := by
        rw [hcounts.2]
        exact hj
      have hmapped : i <
          (code.right.map (fun row => row.ports.map (fun edge =>
            ClosedSideLookupUniform.vertexLookup edge.val
              code.toNumeric.2.1))).length := by
        simpa using hc
      have hsmapped : i <
          (source.constraints.map RawConstraint.scope).length := by
        simpa using hj
      have hscope_i :
          (code.right[i]).ports.map (fun edge =>
            ClosedSideLookupUniform.vertexLookup edge.val
              code.toNumeric.2.1) =
            (source.constraints[i]).scope := by
        have h := congrArg (fun xs : List (List ℕ) => xs[i]?) hscope
        change (code.right.map (fun row => row.ports.map (fun edge =>
          ClosedSideLookupUniform.vertexLookup edge.val
            code.toNumeric.2.1)))[i]? =
          (source.constraints.map RawConstraint.scope)[i]? at h
        apply Option.some.inj
        simpa only [List.getElem?_eq_getElem hmapped,
          List.getElem?_eq_getElem hsmapped,
          List.getElem_map] using h
      have hlabel_i := caiFuForwardRightLabel_at source c
      apply RawConstraint.ext
      · simpa [caiFuReverseIncidence, caiFuForwardIncidenceCode,
          caiFuIndexedRightRelabel, RawCode.toNumeric, Row.toNumeric,
          List.getElem_mapIdx, Row.mapLabel, source, c,
          RawInstance.constraintAt, SymPlGH.Encoding.Table.entry]
          using hlabel_i
      · simpa [caiFuReverseIncidence, caiFuForwardIncidenceCode,
          caiFuIndexedRightRelabel, RawCode.toNumeric, Row.toNumeric,
          List.getElem_mapIdx, List.getElem_map, source, code,
          Function.comp_def, hc]
          using hscope_i

/-- The certified reverse source of the forward parity code has the
original numeric CSP instance as its value-bearing first component. -/
theorem caiFuForward_reverseSource_raw
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuEQcRawReverseSourceFor P _
      (caiFuHadamardRightValid_base P)
      (caiFuForwardIncidenceSource P input)).val.1 =
        input.val.1 := by
  let forward := caiFuForwardIncidenceSource P input
  have hperm : rawCodeRightMajorPermutation forward.val
      forward.property.rightOnce =
        Equiv.refl (Fin forward.val.edgeCount) :=
    caiFuRightMajorPermutation_refl forward.val
      forward.property.rightOnce
      (caiFuForwardIncidenceCode_rightMajor P input)
  rw [caiFuEQcRawReverseSourceFor_val]
  change caiFuReverseIncidence
    (forward.val.renameEdges
      (rawCodeRightMajorPermutation forward.val
        forward.property.rightOnce)).toNumeric = input.val.1
  rw [hperm]
  rw [RawCode.renameEdges_refl]
  simpa [forward, caiFuForwardIncidenceSource]
    using caiFuForward_reverseIncidence P input

private theorem caiFuFixedIncidenceValue_eq_of_raw
    (P : Presentation 2)
    (first second : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (hraw : first.val.1 = second.val.1) :
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList P.palette.right) first =
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList P.palette.right) second := by
  rcases first with ⟨⟨rawFirst, geometryFirst⟩, hfirst⟩
  rcases second with ⟨⟨rawSecond, geometrySecond⟩, hsecond⟩
  dsimp at hraw ⊢
  subst rawSecond
  rfl

/-- The forward checked planar `#CSP(F)` instance and its unrestricted
`EQᶜ(F̂)` image obey Cai–Fu's exact two-per-variable value law. -/
theorem caiFuForwardIncidence_exactValue
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (2 : P.K) ^ input.val.1.variableCount *
      caiFuEQcRawValue
        (P.palette.right.map
          (Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K))))
        (caiFuForwardIncidenceSource P input) =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right) input := by
  have hvalue := caiFuEQcRawReverseSource_exactValue P
    (caiFuForwardIncidenceSource P input)
  have hsame := caiFuFixedIncidenceValue_eq_of_raw P
    (caiFuEQcRawReverseSourceFor P _
      (caiFuHadamardRightValid_base P)
      (caiFuForwardIncidenceSource P input))
    input (caiFuForward_reverseSource_raw P input)
  rw [hsame] at hvalue
  change (2 : P.K) ^ (caiFuForwardIncidenceCode P input).left.length *
    caiFuEQcRawValue
      (P.palette.right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))))
      (caiFuForwardIncidenceSource P input) =
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList P.palette.right) input at hvalue
  rw [caiFuForwardIncidenceCode_left_length P input] at hvalue
  exact hvalue

end SymPlGH.Bridge
