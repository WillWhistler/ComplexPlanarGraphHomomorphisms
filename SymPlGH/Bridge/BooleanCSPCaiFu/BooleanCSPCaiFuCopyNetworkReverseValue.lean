module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant
public import SymPlGH.Core.UnitIncidenceCopySum
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Direct copy network value of reverse CSP incidence

The direct copy tensor counts one colour for each left row, even
when it has no incident edges. The right rows then read those colours
through the reverse-incidence variable-owner map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Problem
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- The direct Boolean copy tensor is the sum of the two constant
vertex-colour indicators, including the arity-zero value two. -/
theorem caiFuCopySignature_row_eq_unitIncidenceCopyWeight {e : ℕ}
    (assignment : Fin e → Fin 2) (row : Row e) :
    (caiFuCopySignature (F := F) row.ports.length).table
        (fun port => assignment (row.ports.get port)) =
      SymPlGH.unitIncidenceCopyWeight assignment row := by
  simp only [caiFuCopySignature,
    SymPlGH.unitIncidenceCopyWeight,
    Fin.sum_univ_two]
  simp only [funext_iff]
  congr 1 <;> congr 1

private theorem caiFuCopyRowValue_ofGet {e : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin e → Fin 2)
    (row : Row e)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : sig.table
        (fun port : Fin sig.arity =>
          assignment (row.ports.get
            ⟨port.val, by simpa [harity] using port.isLt⟩)) =
        SymPlGH.unitIncidenceCopyWeight assignment row) :
    rowValue side assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      SymPlGH.unitIncidenceCopyWeight assignment row := by
  cases hget
  rcases row with ⟨label, ports⟩
  change rowValue side assignment ⟨ports.length, ports⟩ = _
  simp only [rowValue]
  simp only [dite_eq_left hlabel]
  simp only [dite_eq_left harity.symm]
  exact htable

/-- A degree-labelled left row in the finite direct-copy palette is
exactly its one-variable copy weight. -/
theorem caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight {e : ℕ}
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ)
    (assignment : Fin e → Fin 2) (row : Row e)
    (hdegree : row.ports.length < maxArity + 2) :
    rowValue (caiFuBoundedCopyPalette right maxArity).left
        assignment (row.mapLabel (fun _ => row.ports.length)) =
      SymPlGH.unitIncidenceCopyWeight assignment row := by
  rcases row with ⟨oldLabel, ports⟩
  change ports.length < maxArity + 2 at hdegree
  have hlabel : ports.length <
      (caiFuBoundedCopyPalette right maxArity).left.length := by
    simpa [caiFuBoundedCopyPalette] using hdegree
  have hget :
      (caiFuBoundedCopyPalette right maxArity).left.get
        ⟨ports.length, hlabel⟩ =
          caiFuCopySignature (F := F) ports.length := by
    simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range]
  exact caiFuCopyRowValue_ofGet
    (caiFuBoundedCopyPalette right maxArity).left
    assignment ⟨oldLabel, ports⟩ hlabel
    (caiFuCopySignature ports.length) hget rfl
    (caiFuCopySignature_row_eq_unitIncidenceCopyWeight (F := F)
      assignment ⟨oldLabel, ports⟩)

private theorem caiFuCopyRowMapLabel_self
    {edgeCount : ℕ} (row : Row edgeCount) :
    row.mapLabel (fun _ => row.label) = row := by
  cases row
  rfl

/-- Direct copy rows reduce a complete bipartite network to one
Boolean colour per left row. This includes zero-port left rows. -/
theorem caiFuBoundedCopy_holant_eq_leftColourSum
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    holant (caiFuBoundedCopyPalette right code.edgeCount)
        (caiFuLeftArityRelabel code) =
      ∑ leftColour : Fin code.left.length → Fin 2,
        (code.right.map
          (rowValue right
            (SymPlGH.edgeColourOfVertices
              code.left hleft leftColour))).prod := by
  let rightWeight : (Fin code.edgeCount → Fin 2) → F :=
    fun assignment =>
      (code.right.map (rowValue right assignment)).prod
  have hdegree := code.row_degree_le_edgeCount hleft hright
  calc
    holant (caiFuBoundedCopyPalette right code.edgeCount)
        (caiFuLeftArityRelabel code) =
      ∑ assignment : Fin code.edgeCount → Fin 2,
        (code.left.map
          (SymPlGH.unitIncidenceCopyWeight assignment)).prod *
          rightWeight assignment := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      have hleftProduct :
          (((caiFuLeftArityRelabel code).left).map
            (rowValue
              (caiFuBoundedCopyPalette right code.edgeCount).left
              assignment)).prod =
            (code.left.map
              (SymPlGH.unitIncidenceCopyWeight assignment)).prod := by
        simp only [caiFuLeftArityRelabel,
          RawCode.mapRowLabels, List.map_map]
        congr 1
        apply List.map_congr_left
        intro row hrow
        have hlt : row.ports.length < code.edgeCount + 2 := by
          have h := hdegree.1 row hrow
          omega
        exact caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight
          right code.edgeCount assignment row hlt
      have hrightProduct :
          (((caiFuLeftArityRelabel code).right).map
            (rowValue right assignment)).prod =
            rightWeight assignment := by
        simp only [caiFuLeftArityRelabel,
          RawCode.mapRowLabels, List.map_map]
        change (code.right.map fun row =>
          rowValue right assignment
            (row.mapLabel (fun _ => row.label))).prod = _
        simp [rightWeight, caiFuCopyRowMapLabel_self]
      exact congrArg₂ (· * ·) hleftProduct hrightProduct
    _ = _ := SymPlGH.sum_unitIncidenceCopyWeight
      code.left hleft rightWeight

/-- The reverse CSP constraint associated with one ordered physical
right row. -/
def caiFuReverseConstraint
    (code : RawCode) (row : Row code.edgeCount) : RawConstraint where
  label := row.label
  scope := row.ports.map fun edge =>
    ClosedSideLookupUniform.vertexLookup edge.val code.toNumeric.2.1

/-- The constraints of the reverse incidence instance are the reverse constraints of the right
    rows. -/
@[simp] theorem caiFuReverseIncidence_constraints
    (code : RawCode) :
    (caiFuReverseIncidence code.toNumeric).constraints =
      code.right.map (caiFuReverseConstraint code) := by
  simp [caiFuReverseIncidence, caiFuReverseConstraint,
    RawCode.toNumeric, Row.toNumeric,
    List.map_map, Function.comp_def]

/-- The typed reverse code exposes its left-row count directly, so
its assignment domain is the left-row colour domain. -/
def caiFuReverseRaw (code : RawCode) : RawInstance where
  variableCount := code.left.length
  constraints := code.right.map (caiFuReverseConstraint code)

/-- The raw reverse of a code is the reverse incidence of its numeric form. -/
theorem caiFuReverseRaw_eq (code : RawCode) :
    caiFuReverseRaw code =
      caiFuReverseIncidence code.toNumeric := by
  apply RawInstance.ext
  · simp [caiFuReverseRaw, caiFuReverseIncidence,
      RawCode.toNumeric]
  · simp [caiFuReverseRaw, caiFuReverseIncidence_constraints]

/-- The raw reverse of a valid code is well formed for the right language. -/
theorem caiFuReverseRaw_wellFormed
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hrightValid : ∀ row ∈ code.right, row.Valid right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    (caiFuReverseRaw code).WellFormed
      (languageOfList right).toIndexedArityFamily := by
  rw [caiFuReverseRaw_eq]
  exact caiFuReverseIncidence_wellFormed right code
    hrightValid hleft

/-- One reverse CSP local factor reads the same assignment as its
original right Holant row after each edge is assigned its left colour. -/
theorem caiFuReverseConstraint_weightAt
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (row : Row code.edgeCount)
    (hvalid : row.Valid right)
    (hitem : (caiFuReverseConstraint code row).WellFormed
      (languageOfList right).toIndexedArityFamily code.left.length)
    (leftColour : Fin code.left.length → Fin 2) :
    (caiFuReverseConstraint code row).weightAt
        (languageOfList right) code.left.length leftColour =
      rowValue right
        (SymPlGH.edgeColourOfVertices
          code.left hleft leftColour) row := by
  rw [RawConstraint.weightAt_checked
    (languageOfList right) code.left.length
    (caiFuReverseConstraint code row) hitem leftColour]
  unfold rowValue
  rw [dite_eq_left hvalid.1, dite_eq_left hvalid.2]
  change (right.get ⟨row.label, hvalid.1⟩).table
      (fun port => leftColour
        (SymPlGH.Encoding.Table.boundedEntry
          (caiFuReverseConstraint code row).scope
          hitem.scopeLength hitem.variables_lt port)) =
    (right.get ⟨row.label, hvalid.1⟩).table
      (fun port => SymPlGH.edgeColourOfVertices
        code.left hleft leftColour
          (row.ports.get ⟨port.val,
            by simpa [hvalid.2] using port.isLt⟩))
  congr 1
  funext port
  let edge : Fin code.edgeCount :=
    row.ports.get ⟨port.val,
      by simpa [hvalid.2] using port.isLt⟩
  have hentry :
      (SymPlGH.Encoding.Table.boundedEntry
        (caiFuReverseConstraint code row).scope
        hitem.scopeLength hitem.variables_lt port).val =
      ClosedSideLookupUniform.vertexLookup edge.val
        code.toNumeric.2.1 := by
    simp [SymPlGH.Encoding.Table.boundedEntry,
      SymPlGH.Encoding.Table.entry,
      caiFuReverseConstraint, edge,
      List.get_eq_getElem, List.getElem_map]
  have howner :
      SymPlGH.Encoding.Table.boundedEntry
        (caiFuReverseConstraint code row).scope
        hitem.scopeLength hitem.variables_lt port =
      ((sidePortEquiv code.left hleft).symm edge).1 := by
    apply Fin.ext
    exact hentry.trans
      (caiFuReverseOwner_eq_inverse code hleft edge)
  change leftColour
      (SymPlGH.Encoding.Table.boundedEntry
        (caiFuReverseConstraint code row).scope
        hitem.scopeLength hitem.variables_lt port) =
    leftColour ((sidePortEquiv code.left hleft).symm edge).1
  rw [howner]

/-- For every left-row colouring, the reverse CSP's ordered right
constraint product is the original Holant right-row product. -/
theorem caiFuReverseIncidence_assignmentWeight
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hrightValid : ∀ row ∈ code.right, row.Valid right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (leftColour : Fin code.left.length → Fin 2) :
    ((caiFuReverseRaw code).denoteWeighted
      (languageOfList right)
      (caiFuReverseRaw_wellFormed right code
        hrightValid hleft)).assignmentWeight leftColour =
    (code.right.map (rowValue right
      (SymPlGH.edgeColourOfVertices
        code.left hleft leftColour))).prod := by
  let source := caiFuReverseRaw code
  let hwell := caiFuReverseRaw_wellFormed right code
    hrightValid hleft
  rw [RawInstance.assignmentWeight_eq_rawProduct
    (languageOfList right) source hwell leftColour]
  change ((code.right.map (caiFuReverseConstraint code)).map
    (fun item => item.weightAt (languageOfList right)
      code.left.length leftColour)).prod = _
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro row hrow
  have hitem :
      (caiFuReverseConstraint code row).WellFormed
        (languageOfList right).toIndexedArityFamily
          code.left.length := by
    exact hwell.constraintWellFormed _
      (by change caiFuReverseConstraint code row ∈
          code.right.map (caiFuReverseConstraint code)
          exact List.mem_map.mpr ⟨row, hrow, rfl⟩)
  exact caiFuReverseConstraint_weightAt right code hleft
    row (hrightValid row hrow) hitem leftColour

/-- The finite direct-copy network has exactly the reverse CSP
partition value, with no isolate or nullary correction factor. -/
theorem caiFuBoundedCopy_holant_eq_reverseRawPartition
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hrightValid : ∀ row ∈ code.right, row.Valid right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    holant (caiFuBoundedCopyPalette right code.edgeCount)
        (caiFuLeftArityRelabel code) =
      ((caiFuReverseRaw code).denoteWeighted
        (languageOfList right)
        (caiFuReverseRaw_wellFormed right code
          hrightValid hleft)).partitionFunction := by
  rw [caiFuBoundedCopy_holant_eq_leftColourSum right code
    hleft hright]
  unfold WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro leftColour _
  exact (caiFuReverseIncidence_assignmentWeight
    right code hrightValid hleft leftColour).symm

/-- The certified reverse source has exactly the direct-copy
partition value after the paid right-major edge permutation. The
source right list may be an arity-compatible transformed language. -/
theorem caiFuEQcRawReverseSourceFor_copyValue
    (P : Presentation 2)
    (sourceRight : List (Statement.Signature P.K 2))
    (hshape : ∀ {edgeCount : ℕ} (row : Row edgeCount),
      row.Valid sourceRight → row.Valid P.palette.right)
    (input : CaiFuEQcRawSource sourceRight) :
    let major := input.val.renameEdges
      (rawCodeRightMajorPermutation input.val
        input.property.rightOnce)
    holant (caiFuBoundedCopyPalette P.palette.right major.edgeCount)
        (caiFuLeftArityRelabel major) =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        (caiFuEQcRawReverseSourceFor P sourceRight hshape input) := by
  let raw := input.val
  let rename := rawCodeRightMajorPermutation raw
    input.property.rightOnce
  let major := raw.renameEdges rename
  have hvalid : ∀ row ∈ major.right,
      row.Valid P.palette.right := by
    intro row hrow
    change row ∈ raw.right.map (Row.mapEdges rename) at hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    exact (Row.valid_mapEdges _ _ _).2
      (hshape old (input.property.rightValid old hold))
  have hcomplete := rawCodeComplete_renameEdges raw
    input.property.leftOnce input.property.rightOnce rename
  have hvalue := caiFuBoundedCopy_holant_eq_reverseRawPartition
    P.palette.right major hvalid hcomplete.1 hcomplete.2
  simpa only [fixedLanguageRawPlanarIncidenceCSPValue,
    caiFuEQcRawReverseSourceFor_val,
    ← caiFuReverseRaw_eq] using hvalue

end SymPlGH.Bridge
