module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotPrincipal

/-!
# One source-paid Smith pivot advances the diagonal prefix

Successful selection, relocation, and the two suffix sweeps clear
the newly processed pivot row and column. The earlier principal
square and the exact matrix/coset solution relation are retained.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

attribute [local irreducible] densePivotStepProgram
  densePivotRelocateCosetProgram denseClearRowSuffixProgram
  denseClearColumnSuffixProgram

/-- A successful prime-power pivot extends the processed diagonal
prefix and separated cut by one physical position. -/
theorem densePivotStepProgram_success_advance
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hprefix : DenseDiagonalPrefix start system) :
    let output := ((densePivotStepProgram p exponent).run
      (start, (system, coset))).2.1
    DenseSystemValid (p ^ exponent) output ∧
      CosetValid (p ^ exponent)
        ((densePivotStepProgram p exponent).run
          (start, (system, coset))).2.2 ∧
      output.1 = system.1 ∧
      output.2.length = system.2.length ∧
      ((densePivotStepProgram p exponent).run
        (start, (system, coset))).2.2.1 = output.1 ∧
      DenseProcessedBlockSeparated (start + 1) output ∧
      DenseDiagonalPrefix (start + 1) output := by
  let relocated := (densePivotRelocateCosetProgram p exponent).run
    (start, (system, coset))
  have hrelocated := densePivotRelocateCosetProgram_success_valid
    p exponent start system coset hvalid hcoset hwidth hfound
  have hrelocatedValid := hrelocated.2.1
  have hrelocatedCoset := hrelocated.2.2.1
  have hrelocatedWidth := hrelocated.2.2.2.1
  have hrelocatedCompatible := hrelocated.2.2.2.2
  have hrelocatedInvariant :=
    densePivotRelocateCosetProgram_success_invariants
      p exponent start system coset hp hvalid hfound hseparated
  have hrelocatedSeparated := hrelocatedInvariant.1
  have hrelocatedCommon := hrelocatedInvariant.2.1
  have hrelocatedRows := hrelocatedInvariant.2.2
  obtain ⟨selectedRow, hselectedRow, selectedColumn,
      hselectedColumn, _, hrowActive, hcolumnActive,
      _, _, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  have hstartRow : start < relocated.2.1.2.length := by
    rw [hrelocatedRows]
    exact lt_of_le_of_lt hrowActive hselectedRow
  have hselectedValid := hvalid.2 system.2[selectedRow]
    (List.getElem_mem hselectedRow)
  have hstartColumn : start < relocated.2.1.1 := by
    rw [hrelocatedWidth]
    exact lt_of_le_of_lt hcolumnActive
      (by rw [← hselectedValid.1]; exact hselectedColumn)
  have hexponent : 0 < exponent := by omega
  have hdivisor : p ^ relocated.1.1 ∣ p ^ exponent := by
    rw [hrelocated.1]
    exact Nat.pow_dvd_pow p (Nat.le_of_lt hfound)
  have hrelocatedPhysical :
      start < relocated.2.1.2[start].1.length := by
    rw [(hrelocatedValid.2 relocated.2.1.2[start]
      (List.getElem_mem hstartRow)).1]
    exact hstartColumn
  have hpivot := densePivotRelocateCosetProgram_success_pivot
    p exponent start system coset hvalid hfound
  dsimp only at hpivot
  have hpivotEq : relocated.2.1.2[start].1[start] =
      relocated.1.2.2.2 := by
    simpa only [relocated,
      List.getElem?_eq_getElem hstartRow,
      List.getElem?_eq_getElem hrelocatedPhysical,
      Option.getD_some] using hpivot.1
  have hpivotNonzero : relocated.2.1.2[start].1[start] ≠ 0 :=
    hpivotEq.symm ▸ hpivot.2.1
  have hpivotVal : truncatedPVal p exponent
      relocated.2.1.2[start].1[start] = relocated.1.1 := by
    rw [hpivotEq]
    exact hpivot.2.2
  obtain ⟨rowSystem, hrowRun, hrowValid, hrowShape,
      hrowSeparated, hrowCommon, _⟩ :=
    denseClearRowSuffixProgram_invariants p exponent
      (p ^ relocated.1.1) start relocated.2.1
      hrelocatedValid hdivisor hstartRow hstartColumn
      hrelocatedSeparated hrelocatedCommon
  have hrowSystemEq :
      ((denseClearRowSuffixProgram p exponent).run
        (start, relocated.2.1)).2.2 = rowSystem := by
    exact congrArg (fun result : ℕ × (ℕ × DenseSystemWord) =>
      result.2.2) hrowRun
  have hrowCosetWidth : relocated.2.2.1 = rowSystem.1 := by
    rw [hrelocatedCompatible, hrowShape.1]
  have hrowStart : start < rowSystem.1 := by
    rw [hrowShape.1]
    exact hstartColumn
  have hrowPhysical : start < rowSystem.2.length := by
    rw [hrowShape.2]
    exact hstartRow
  have hrowPivotRaw := denseClearRowSuffixProgram_pivot
    p exponent start relocated.2.1 hrelocatedValid
      hstartRow hstartColumn
  rw [hrowSystemEq] at hrowPivotRaw
  have hrowPhysicalColumn :
      start < rowSystem.2[start].1.length := by
    rw [(hrowValid.2 rowSystem.2[start]
      (List.getElem_mem hrowPhysical)).1]
    exact hrowStart
  have hrowPivotEq : rowSystem.2[start].1[start] =
      relocated.2.1.2[start].1[start] := by
    simpa [List.getElem?_eq_getElem hrowPhysical,
      List.getElem?_eq_getElem hrowPhysicalColumn,
      List.getElem?_eq_getElem hstartRow,
      List.getElem?_eq_getElem hrelocatedPhysical] using
        hrowPivotRaw
  have hrowPivotNonzero : rowSystem.2[start].1[start] ≠ 0 :=
    hrowPivotEq.symm ▸ hpivotNonzero
  have hrowPivotVal : truncatedPVal p exponent
      rowSystem.2[start].1[start] = relocated.1.1 := by
    rw [hrowPivotEq]
    exact hpivotVal
  have hrowCommonExact : DenseActiveDivisible
      (p ^ truncatedPVal p exponent
        rowSystem.2[start].1[start]) start rowSystem := by
    simpa only [hrowPivotVal] using hrowCommon
  have hrelocatedCommonExact : DenseActiveDivisible
      (p ^ truncatedPVal p exponent
        relocated.2.1.2[start].1[start]) start relocated.2.1 := by
    simpa only [hpivotVal] using hrelocatedCommon
  obtain ⟨outputSystem, outputCoset, hcolumnRun,
      houtputValid, houtputCoset, houtputWidth, houtputRows,
      houtputCompatible, houtputSeparated, _⟩ :=
    denseClearColumnSuffixProgram_invariants p exponent
      (p ^ relocated.1.1) start rowSystem relocated.2.2
      hrowValid hrelocatedCoset hrowCosetWidth hdivisor
      hrowPhysical hrowStart hrowSeparated hrowCommon
  have hcolumnSystemEq :
      ((denseClearColumnSuffixProgram p exponent).run
        (start, (rowSystem, relocated.2.2))).2.2.1 =
          outputSystem := by
    exact congrArg (fun result : ℕ ×
      (ℕ × (DenseSystemWord × CosetWord)) => result.2.2.1)
        hcolumnRun
  have hcolumnPairEq :
      ((denseClearColumnSuffixProgram p exponent).run
        (start, (rowSystem, relocated.2.2))).2.2 =
          (outputSystem, outputCoset) := by
    exact congrArg (fun result : ℕ ×
      (ℕ × (DenseSystemWord × CosetWord)) => result.2.2)
        hcolumnRun
  have hstepPairEq :
      ((densePivotStepProgram p exponent).run
        (start, (system, coset))).2 =
          (outputSystem, outputCoset) := by
    have hsuccess := densePivotStepProgram_success_run
      p exponent start system coset hfound
    dsimp only at hsuccess
    simpa only [relocated, hrowSystemEq, hcolumnPairEq]
      using hsuccess
  have hprincipal : DensePrincipalAgreement start system
      outputSystem := by
    have hrelocatedAgreement :=
      densePivotRelocateCosetProgram_principalAgreement
        p exponent start system coset hvalid hfound
    have hrowAgreement :=
      denseClearRowSuffixProgram_principalAgreement
        p exponent start relocated.2.1 rowSystem
          hrelocatedValid hstartRow hstartColumn
          hrowSystemEq hrowShape.1 hrowShape.2
    have hcolumnAgreement :=
      denseClearColumnSuffixProgram_principalAgreement
        p exponent start rowSystem outputSystem relocated.2.2
          hrowValid hrelocatedCoset hrowCosetWidth
          hrowPhysical hrowStart hcolumnSystemEq
          houtputWidth houtputRows
    exact densePrincipalAgreement_trans start system
      rowSystem outputSystem
        (densePrincipalAgreement_trans start system
          relocated.2.1 rowSystem hrelocatedAgreement
            hrowAgreement) hcolumnAgreement
  have hrowZero : ∀ column : ℕ,
      start < column → column < outputSystem.1 →
      ((outputSystem.2[start]?.getD ([], 0)).1[column]?.getD 0) = 0 := by
    intro column hactive hphysical
    have hcolumnPhysical : column < rowSystem.1 := by
      rw [← houtputWidth]
      exact hphysical
    have hzero := denseClearColumnSuffixProgram_zero_physical
      p exponent start rowSystem relocated.2.2 hp hexponent
      hrowValid hrelocatedCoset hrowCosetWidth
      hrowPhysical hrowStart hrowPhysicalColumn hrowPivotNonzero
      hrowCommonExact column hactive hcolumnPhysical
    rw [hcolumnSystemEq] at hzero
    exact hzero
  have hcolumnZero : ∀ row : ℕ,
      start < row → row < outputSystem.2.length →
      ((outputSystem.2[row]?.getD ([], 0)).1[start]?.getD 0) = 0 := by
    intro row hactive hphysical
    have hrowRelocated : row < relocated.2.1.2.length := by
      rw [← hrowShape.2, ← houtputRows]
      exact hphysical
    have hrowRowSystem : row < rowSystem.2.length := by
      rw [← houtputRows]
      exact hphysical
    have hzero := denseClearRowSuffixProgram_zero_physical
      p exponent start relocated.2.1 hp hexponent
      hrelocatedValid hstartRow hstartColumn
      hrelocatedPhysical hpivotNonzero hrelocatedCommonExact
      row hactive hrowRelocated
    rw [hrowSystemEq] at hzero
    have hsame := denseClearColumnSuffixProgram_otherColumn
      p exponent start row start rowSystem relocated.2.2
      hrowValid hrelocatedCoset hrowCosetWidth
      hrowPhysical hrowStart hrowRowSystem hrowStart
      (le_refl _)
    rw [hcolumnSystemEq] at hsame
    exact hsame.trans hzero
  have houtputCut := denseProcessedBlockSeparated_succ
    start outputSystem houtputSeparated hrowZero hcolumnZero
  have houtputPrefixStart := hprincipal.prefix
    start system outputSystem hprefix houtputSeparated
  have houtputPrefix := denseDiagonalPrefix_succ
    start outputSystem houtputPrefixStart
      houtputSeparated hrowZero
  dsimp only
  rw [hstepPairEq]
  exact ⟨houtputValid, houtputCoset,
    houtputWidth.trans (hrowShape.1.trans hrelocatedWidth),
    houtputRows.trans (hrowShape.2.trans hrelocatedRows),
    houtputCompatible, houtputCut, houtputPrefix⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
