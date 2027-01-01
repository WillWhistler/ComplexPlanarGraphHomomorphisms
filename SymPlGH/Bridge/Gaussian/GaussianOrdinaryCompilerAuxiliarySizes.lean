module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledModeWord
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySignedPfaffianExpansion

/-!
# Exact auxiliary dimensions of the ordinary compiled packet

The source-paid local packet counts also determine the actual
auxiliary token rows and the augmented matrix dimension. Supported
ordinary Boolean assignments force an even total auxiliary count,
so the compiler's optional zero-coupled dummy is absent on every
nonzero Holant term.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Recursive auxiliary blocks use exactly the source-paid prefix
sum printed at each vertex by the compiler. -/
theorem ordinaryAuxiliaryRows_getElem
    (counts : List ℕ) (offset : ℕ)
    (index : ℕ) (hindex : index < counts.length) :
    (ordinaryAuxiliaryRows counts offset)[index]'(by
      rw [ordinaryAuxiliaryRows_length]
      exact hindex) =
      (List.range counts[index]).map fun mode =>
        offset + (counts.take index).sum + mode := by
  induction counts generalizing offset index with
  | nil => simp at hindex
  | cons count rest ih =>
      cases index with
      | zero =>
          simp [ordinaryAuxiliaryRows]
      | succ index =>
          have hrest : index < rest.length := by
            simpa using hindex
          simp only [ordinaryAuxiliaryRows,
            List.getElem_cons_succ,
            List.getElem_cons_succ,
            List.take_succ_cons, List.sum_cons]
          rw [ih (offset + count) index hrest]
          simp [Nat.add_assoc]

/-- For a valid public row, its auxiliary token frame count agrees
with the exact count stored in its supplied chart packet. -/
theorem ordinaryAuxiliaryTokens_left_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.left.length) :
    ((flatRowOrdinaryAuxiliaryTokensProgram tables false).run
      (flattenRow row)).length =
      ordinaryRowAuxiliaryCount tables false row := by
  change ((flatRowOrdinaryAuxiliaryTokensProgram tables false).run
    (row.label, row.ports.map Fin.val)).length = _
  rw [flatRowOrdinaryAuxiliaryTokensProgram_left
    tables ⟨row.label, hlabel⟩
    (row.ports.map Fin.val)]
  rw [List.length_replicate]
  exact (ordinaryRowAuxiliaryCount_left_chart
    tables row hlabel).symm

/-- For a right row with a valid label, the auxiliary token list of its flattened row has the row's
    auxiliary count as length. -/
theorem ordinaryAuxiliaryTokens_right_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.right.length) :
    ((flatRowOrdinaryAuxiliaryTokensProgram tables true).run
      (flattenRow row)).length =
      ordinaryRowAuxiliaryCount tables true row := by
  change ((flatRowOrdinaryAuxiliaryTokensProgram tables true).run
    (row.label, row.ports.map Fin.val)).length = _
  rw [flatRowOrdinaryAuxiliaryTokensProgram_right
    tables ⟨row.label, hlabel⟩
    (row.ports.map Fin.val)]
  rw [List.length_replicate]
  exact (ordinaryRowAuxiliaryCount_right_chart
    tables row hlabel).symm

/-- On official well-formed codes, flattening all printed auxiliary
frames has length exactly the sum of the printed local packet ranks. -/
theorem rawCodeOrdinaryAuxiliaryTokens_length_eq_counts_sum
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette) :
    ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
      code).length =
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).sum := by
  rw [rawCodeOrdinaryAuxiliaryTokensProgram,
    Program.comp_run,
    flattenFramedList_run,
    rawCodeOrdinaryAuxiliaryTokenRowsProgram_run,
    ordinaryCompiledAuxiliaryCounts_rows]
  simp only [List.flatten_append, List.length_append,
    List.sum_append]
  congr 1
  · rw [List.length_flatten, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row hrow
    exact ordinaryAuxiliaryTokens_left_length
      tables row (hcode.1 row hrow).choose
  · rw [List.length_flatten, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row hrow
    exact ordinaryAuxiliaryTokens_right_length
      tables row (hcode.2.1 row hrow).choose

private theorem localEven_totalEven
    {α : Type} (blocks : List (List α × List α))
    (heven : ∀ block ∈ blocks,
      (block.1.length + block.2.length) % 2 = 0) :
    ((physicalModeBlocks blocks).length +
      (auxiliaryModeBlocks blocks).length) % 2 = 0 := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      have hblock := heven block (by simp)
      have hrest : ∀ b ∈ rest,
          (b.1.length + b.2.length) % 2 = 0 := by
        intro b hb
        exact heven b (by simp [hb])
      have htail := ih hrest
      simp only [physicalModeBlocks, auxiliaryModeBlocks,
        List.flatMap_cons, List.length_append] at ⊢
      change ((block.1.length +
        (physicalModeBlocks rest).length) +
        (block.2.length +
          (auxiliaryModeBlocks rest).length)) % 2 = 0
      omega

private theorem ordinaryCompiledPhysicalWord_even
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (physicalModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length %
        2 = 0 := by
  rw [ordinaryCompiledModeBlocks_physicalWord]
  simp only [List.length_map, List.length_append]
  let width := ordinaryOccupiedWidth assignment
  have hleft : (sidePorts code.left).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.1, List.count_finRange]
  have hright : (sidePorts code.right).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.2, List.count_finRange]
  have hleftLen :
      (leftWireModeWord width (sidePorts code.left)).length =
        ((sidePorts code.left).map width).sum := by
    simp [leftWireModeWord, leftWireModeBlock,
      wireModeBlock, List.length_flatMap]
  have hrightLen :
      (rightWireModeWord width (sidePorts code.right)).length =
        ((sidePorts code.right).map width).sum := by
    simp [rightWireModeWord, rightWireModeBlock,
      wireModeBlock, List.length_flatMap]
  rw [hleftLen, hrightLen]
  have hsumLeft := (hleft.map width).sum_eq
  have hsumRight := (hright.map width).sum_eq
  rw [hsumLeft, hsumRight]
  omega

/-- A supported Boolean assignment forces the compiler's complete
auxiliary suffix to have even length. Thus its padded pair count is
exactly half of the actual auxiliary dimension on every nonzero
term; a zero-coupled dummy can occur only on an unsupported term. -/
theorem ordinarySupported_auxiliaryCount_even
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment) :
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code).sum %
      2 = 0 := by
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have htotal := localEven_totalEven blocks
    (ordinaryCompiledModeBlocks_localEven tables code
      hcode assignment hsupported)
  have hphysical := ordinaryCompiledPhysicalWord_even
    tables code hcode assignment
  have haux := ordinaryCompiledModeBlocks_auxiliaryWord
    tables code assignment
  have hauxLen :
      (auxiliaryModeBlocks blocks).length =
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
          code).sum := by
    simpa only [List.length_map, List.length_range] using
      congrArg List.length haux
  change (physicalModeBlocks blocks).length % 2 = 0
    at hphysical
  omega

/-- On a supported assignment, the actual packet already has even
dimension. The compiler's padded pair count introduces no dummy. -/
theorem ordinarySupported_auxiliaryPairCount_exact
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment) :
    2 * ordinaryAuxiliaryPairCount tables code =
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).sum := by
  have heven := ordinarySupported_auxiliaryCount_even
    tables code hcode assignment hsupported
  have hsize := rawCodeOrdinaryAuxiliaryTokens_length_eq_counts_sum
    tables code hcode
  change 2 *
    ((((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
      code).length +
      ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
        code).length % 2) / 2) = _
  rw [hsize, heven]
  omega

/-- Evenness of the supplied auxiliary total alone removes the
compiler's padded dummy; local chart coefficients play no role. -/
theorem ordinaryEvenAuxiliaryPairCount_exact
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (heven : ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).sum % 2 = 0) :
    2 * ordinaryAuxiliaryPairCount tables code =
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).sum := by
  have hsize := rawCodeOrdinaryAuxiliaryTokens_length_eq_counts_sum
    tables code hcode
  change 2 *
    ((((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
      code).length +
      ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
        code).length % 2) / 2) = _
  rw [hsize, heven]
  omega

end SymPlGH.Bridge.Gaussian
