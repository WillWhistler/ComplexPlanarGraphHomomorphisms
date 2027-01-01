module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalModeFilter

/-!
# Per-vertex mode blocks after an ordinary occupation choice

The exact sparse compiler prints each vertex's all-occupied numeric
mode list. Filtering those lists independently by an edge assignment
produces the semantic term word in vertex order.  In particular,
filtering does not merge vertices or duplicate a numeric mode.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- The source-paid compiler's numeric vertex-mode blocks retained by
an ordinary Boolean assignment. -/
noncomputable def ordinaryFilteredPlacedModeBlocks
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : List (List ℕ) :=
  (rawCodeOrdinaryNumericPlacedBlocks tables code).map fun block =>
    block.indices.filter (ordinaryKeepNumericMode assignment)

/-- Filtering preserves every source vertex position; the selected
numeric modes at that position are a sublist of its placed modes. -/
theorem ordinaryFilteredPlacedModeBlocks_get
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (index : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables code).length) :
    (ordinaryFilteredPlacedModeBlocks tables code assignment).get
      (Fin.cast (by
        simp [ordinaryFilteredPlacedModeBlocks] :
        (rawCodeOrdinaryNumericPlacedBlocks tables code).length =
          (ordinaryFilteredPlacedModeBlocks
            tables code assignment).length) index) =
    ((rawCodeOrdinaryNumericPlacedBlocks tables code).get
      index).indices.filter
        (ordinaryKeepNumericMode assignment) := by
  simp only [ordinaryFilteredPlacedModeBlocks,
    List.get_eq_getElem, List.getElem_map]
  simp only [Fin.cast]

/-- Filtering source-paid vertex words does not create a sparse-cell
coupling between distinct public vertices. -/
theorem ordinaryFilteredPlacedModeBlocks_crossCell_zero
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (first second : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    (hne : first ≠ second)
    (row column : ℕ)
    (hrow : row ∈
      (ordinaryFilteredPlacedModeBlocks
        tables input.val assignment).get
          (Fin.cast (by
            simp [ordinaryFilteredPlacedModeBlocks] :
            (rawCodeOrdinaryNumericPlacedBlocks
              tables input.val).length =
              (ordinaryFilteredPlacedModeBlocks
                tables input.val assignment).length) first))
    (hcolumn : column ∈
      (ordinaryFilteredPlacedModeBlocks
        tables input.val assignment).get
          (Fin.cast (by
            simp [ordinaryFilteredPlacedModeBlocks] :
            (rawCodeOrdinaryNumericPlacedBlocks
              tables input.val).length =
              (ordinaryFilteredPlacedModeBlocks
                tables input.val assignment).length) second)) :
    numericSkewCell (row, column)
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 = 0 := by
  have hrow' : row ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        first).indices := by
    rw [ordinaryFilteredPlacedModeBlocks_get] at hrow
    exact (List.mem_filter.mp hrow).1
  have hcolumn' : column ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        second).indices := by
    rw [ordinaryFilteredPlacedModeBlocks_get] at hcolumn
    exact (List.mem_filter.mp hcolumn).1
  exact planeInputOrdinarySignedSparseData_crossBlock_zero_at
    tables signing input first second hne row column
      hrow' hcolumn'

private theorem ordinary_filter_flatten_indices
    {K : Type} (blocks : List (NumericPlacedBlock K))
    (keep : ℕ → Bool) :
    ((blocks.map NumericPlacedBlock.indices).flatten).filter keep =
      (blocks.map fun block => block.indices.filter keep).flatten := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simp [List.filter_append, ih]

private theorem ordinary_numeric_filter_auxiliary
    {e : ℕ} (assignment : Fin e → Fin 2)
    (auxiliary : List ℕ) :
    (((auxiliary.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ)).map
      ordinaryCompilerModeNumber).filter
        (ordinaryKeepNumericMode assignment)) =
      (auxiliary.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ)).map
        ordinaryCompilerModeNumber := by
  induction auxiliary with
  | nil => rfl
  | cons mode rest ih =>
      have hge : ¬ 2 * e + mode < 2 * e := by omega
      simp [ordinaryKeepNumericMode,
        ordinaryCompilerModeNumber, hge]

private theorem ordinary_numeric_filter_physical_auxiliary
    {e : ℕ} (assignment : Fin e → Fin 2)
    (physical : List (EdgeModeLetter e ⊕ ℕ))
    (auxiliary : List ℕ) :
    (((physical ++ auxiliary.map Sum.inr).map
      ordinaryCompilerModeNumber).filter
        (ordinaryKeepNumericMode assignment)) =
      ((physical.filter (ordinaryKeepPhysical assignment) ++
        auxiliary.map Sum.inr).map
          ordinaryCompilerModeNumber) := by
  rw [List.map_append, List.filter_append,
    ← ordinaryModeWord_map_filter,
    ordinary_numeric_filter_auxiliary,
    List.map_append]

private theorem ordinary_numeric_filter_zipped_blocks
    {e : ℕ} (assignment : Fin e → Fin 2)
    (physical : List (List (EdgeModeLetter e ⊕ ℕ)))
    (auxiliary : List (List ℕ)) :
    ((physical.zip
      (auxiliary.map fun row =>
        row.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ))).map
          (fun block => ((block.1 ++ block.2).map
            ordinaryCompilerModeNumber).filter
              (ordinaryKeepNumericMode assignment))) =
    (((physical.map fun row =>
      row.filter (ordinaryKeepPhysical assignment)).zip
      (auxiliary.map fun row =>
        row.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ))).map
          (fun block => (block.1 ++ block.2).map
            ordinaryCompilerModeNumber)) := by
  induction physical generalizing auxiliary with
  | nil => cases auxiliary <;> rfl
  | cons row rest ih =>
      cases auxiliary with
      | nil => rfl
      | cons aux remainder =>
          simp only [List.map_cons, List.zip_cons_cons]
          rw [ordinary_numeric_filter_physical_auxiliary, ih]

/-- The filtered per-vertex blocks concatenate to the complete
semantic numeric word, with precisely its compiler order. -/
theorem ordinaryFilteredPlacedModeBlocks_flatten
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (ordinaryFilteredPlacedModeBlocks
      tables code assignment).flatten =
      (interleavedModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment)).map
          ordinaryCompilerModeNumber := by
  rw [ordinaryCompiledNumericWord_eq_placedFilter
    tables code hwell assignment]
  exact (ordinary_filter_flatten_indices
    (rawCodeOrdinaryNumericPlacedBlocks tables code)
      (ordinaryKeepNumericMode assignment)).symm

/-- The source-paid filtered numeric blocks coincide **vertex by
vertex** with the semantic occupied physical-plus-auxiliary blocks. -/
theorem ordinaryFilteredPlacedModeBlocks_eq_semantic
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    ordinaryFilteredPlacedModeBlocks tables code assignment =
      (ordinaryCompiledModeBlocks tables code assignment).map
        (fun block => (block.1 ++ block.2).map
          ordinaryCompilerModeNumber) := by
  unfold ordinaryFilteredPlacedModeBlocks
  have hmap :
      (rawCodeOrdinaryNumericPlacedBlocks tables code).map
        (fun block => block.indices.filter
          (ordinaryKeepNumericMode assignment)) =
      ((rawCodeOrdinaryNumericPlacedBlocks tables code).map
        NumericPlacedBlock.indices).map
          (fun row => row.filter
            (ordinaryKeepNumericMode assignment)) := by
    simp [List.map_map]
  rw [hmap]
  rw [rawCodeOrdinaryNumericPlacedBlocks_indices_allOne
    tables code hwell]
  unfold ordinaryCompiledModeBlocks
  conv_rhs =>
    rw [ordinaryCodePhysicalBlocks_filter_allOne
      code assignment]
  simpa only [List.map_map, Function.comp_def] using
    ordinary_numeric_filter_zipped_blocks assignment
      (ordinaryCodePhysicalBlocks code
        (fun _ => (1 : Fin 2)))
      (ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code) 0)

/-- On a supported term, every filtered vertex block has even
cardinality. This is the actual chart-support parity, transported
through the source-paid numeric placement. -/
theorem ordinaryFilteredPlacedModeBlocks_localEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment) :
    ∀ block ∈ ordinaryFilteredPlacedModeBlocks
      tables code assignment,
      block.length % 2 = 0 := by
  rw [ordinaryFilteredPlacedModeBlocks_eq_semantic
    tables code hwell assignment]
  intro block hblock
  obtain ⟨semantic, hsemantic, rfl⟩ :=
    List.mem_map.mp hblock
  have heven := ordinaryCompiledModeBlocks_localEven
    tables code hwell assignment hsupported
      semantic hsemantic
  simpa only [List.length_map,
    List.length_append] using heven

/-- Filtering retains exactly one block for each public vertex,
including vertices with an empty retained mode list. -/
theorem ordinaryFilteredPlacedModeBlocks_length
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    (ordinaryFilteredPlacedModeBlocks
      tables code assignment).length =
        code.left.length + code.right.length := by
  simp [ordinaryFilteredPlacedModeBlocks,
    rawCodeOrdinaryNumericPlacedBlocks_length]

end SymPlGH.Bridge.Gaussian
