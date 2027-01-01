module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIndexedRightRelabel
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Bridge.Challenge.ChallengeSemantics
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceProgram

/-!
# Forward incidence source for the unrestricted parity presentation

The checked planar CSP source has a marker-free base incidence code.
Its right rows carry dummy geometry labels, while the matching numeric
CSP code stores the actual fixed-language labels in the same row order.
An indexed relabeling writes those labels on the same physical code,
then the Hadamard-transformed right list makes it an unrestricted
`EQᶜ` raw source. Every source proof is erased from the encoded word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The fixed source constraint's label at one physical right row.
The fallback applies only outside the checked source range. -/
def caiFuForwardRightLabel (source : RawInstance) (index : ℕ) : ℕ :=
  (source.constraints.map RawConstraint.label)[index]?.getD 0

/-- The forward right label at a constraint index is the label of that constraint. -/
theorem caiFuForwardRightLabel_at
    (source : RawInstance)
    (index : Fin source.constraints.length) :
    caiFuForwardRightLabel source index.val =
      (source.constraintAt index).label := by
  simp [caiFuForwardRightLabel, RawInstance.constraintAt,
    SymPlGH.Encoding.Table.entry]

/-- Relabel only the right rows of the supplied complete planar
incidence code. Its left labels are ignored by the parity semantics. -/
def caiFuForwardIncidenceCode
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) : RawCode :=
  caiFuIndexedRightRelabel input.val.2
    (fun index _ => caiFuForwardRightLabel input.val.1 index)

/-- The forward incidence code has the edges of the source code. -/
@[simp] theorem caiFuForwardIncidenceCode_edgeCount
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardIncidenceCode P input).edgeCount =
      input.val.2.edgeCount := rfl

/-- The forward incidence code has one left row per variable of the source instance. -/
@[simp] theorem caiFuForwardIncidenceCode_left_length
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardIncidenceCode P input).left.length =
      input.val.1.variableCount := by
  rw [caiFuForwardIncidenceCode,
    caiFuIndexedRightRelabel_left]
  exact (input.rowCounts P (languageOfList P.palette.right)).1

/-- Every right row has the declared language arity after its
source-paid index label is written, including nullary rows. -/
theorem caiFuForwardIncidenceCode_rightValid
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    ∀ row ∈ (caiFuForwardIncidenceCode P input).right,
      row.Valid
        (P.palette.right.map
          (SymPlGH.Problem.Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))) := by
  intro row hrow
  change row ∈
    input.val.2.right.mapIdx (fun index old =>
      old.mapLabel (fun _ =>
        caiFuForwardRightLabel input.val.1 index)) at hrow
  obtain ⟨index, hindex, rfl⟩ := List.mem_mapIdx.mp hrow
  have hcount := (input.rowCounts P
    (languageOfList P.palette.right)).2
  let c : Fin input.val.1.constraints.length :=
    ⟨index, by rw [← hcount]; exact hindex⟩
  have hlocal := input.val.1.constraint_at_well_formed
    input.property.wellFormed c
  have hlabel : caiFuForwardRightLabel input.val.1 index <
      P.palette.right.length := by
    rw [caiFuForwardRightLabel_at input.val.1 c]
    simpa [languageOfList] using hlocal.label_lt
  refine ⟨?_, ?_⟩
  · change caiFuForwardRightLabel input.val.1 index <
      (P.palette.right.map
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K)))).length
    simpa using hlabel
  have harity := input.rightRow_arity P
    (languageOfList P.palette.right) c
  have hscope : (input.val.1.constraintAt c).scope.length =
      (P.palette.right.get
        ⟨(input.val.1.constraintAt c).label,
          by simpa [languageOfList] using hlocal.label_lt⟩).arity := by
    simpa [languageOfList] using hlocal.scopeLength
  have hindexLabel : caiFuForwardRightLabel input.val.1 index =
      (input.val.1.constraintAt c).label := by
    exact caiFuForwardRightLabel_at input.val.1 c
  simpa [Row.mapLabel, hindexLabel, List.get_eq_getElem] using
    harity.trans hscope

/-- The marker-free checked planar CSP source becomes an unrestricted
Hadamard-parity raw source on exactly the same ordered incidence map. -/
theorem caiFuForwardIncidenceCode_valid
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    CaiFuEQcRawCodeValid
      (P.palette.right.map
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))))
      (caiFuForwardIncidenceCode P input) := by
  have hcounts := input.incidence_counts P
    (languageOfList P.palette.right)
  refine ⟨caiFuForwardIncidenceCode_rightValid P input,
    ?_, ?_, ?_⟩
  · intro edge
    change (sidePorts input.val.2.left).count edge = 1
    exact hcounts.1 edge
  · intro edge
    change (sidePorts (caiFuIndexedRightRelabel input.val.2
      (fun index _ => caiFuForwardRightLabel input.val.1 index)).right).count edge = 1
    rw [caiFuIndexedRightRelabel_sidePorts_right]
    exact hcounts.2 edge
  · exact caiFuIndexedRightRelabel_isPlane input.val.2 _
      (input.code_is_plane P (languageOfList P.palette.right))

/-- The forward source has all arities in one fixed type. -/
def caiFuForwardIncidenceSource
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    CaiFuEQcRawSource
      (P.palette.right.map
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K)))) :=
  ⟨caiFuForwardIncidenceCode P input,
    caiFuForwardIncidenceCode_valid P input⟩

/-- The reverse extractor's unique left-row owner is exactly the
source variable named by each physical occurrence edge. -/
theorem caiFuForward_ownerScope
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (edge : Fin input.val.2.edgeCount) :
    input.val.1.scopeOccurrenceRow[edge.val]? =
      some (ClosedSideLookupUniform.vertexLookup edge.val
        input.val.2.toNumeric.2.1) := by
  let code := input.val.2
  have hleft := (input.incidence_counts P
    (languageOfList P.palette.right)).1
  let position := (sidePortEquiv code.left hleft).symm edge
  have hedge : edgeAt code.left position = edge := by
    exact (sidePortEquiv code.left hleft).apply_symm_apply edge
  have hmem : edge ∈ (code.left.get position.1).ports := by
    rw [← hedge]
    exact List.get_mem _ position.2
  have hscope := input.source_left_edge_scope P
    (languageOfList P.palette.right) position.1 edge hmem
  rw [caiFuReverseOwner_eq_inverse code hleft edge]
  exact hscope

/-- The published forward source's right-shore edge names already
appear in their canonical row-major order. -/
theorem caiFuForwardIncidenceCode_rightMajor
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (sidePorts (caiFuForwardIncidenceCode P input).right).map
      Fin.val =
        List.range (caiFuForwardIncidenceCode P input).edgeCount := by
  change (sidePorts (caiFuIndexedRightRelabel input.val.2
    (fun index _ => caiFuForwardRightLabel input.val.1 index)).right).map
      Fin.val = List.range input.val.2.edgeCount
  rw [caiFuIndexedRightRelabel_sidePorts_right]
  simpa [sidePorts, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def] using
    input.source_right_port_word P
      (languageOfList P.palette.right)

/-- On an already right-major code, canonical right-major
renaming is the identity permutation. -/
theorem caiFuRightMajorPermutation_refl
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount) :
    rawCodeRightMajorPermutation code hright =
      Equiv.refl (Fin code.edgeCount) := by
  ext edge
  have hlength : (sidePorts code.right).length =
      code.edgeCount := by
    simpa using congrArg List.length hmajor
  let index : Fin (sidePorts code.right).length :=
    ⟨edge.val, by rw [hlength]; exact edge.isLt⟩
  have hentry : (sidePorts code.right).get index = edge := by
    apply Fin.ext
    have h := congrArg (fun xs : List ℕ => xs[edge.val]?) hmajor
    simpa [index, List.getElem?_map,
      List.getElem?_eq_getElem index.isLt] using h
  have hperm := rawCodeRightMajorPermutation_get code hright index
  rw [hentry] at hperm
  simpa [index] using congrArg Fin.val hperm

end SymPlGH.Bridge
