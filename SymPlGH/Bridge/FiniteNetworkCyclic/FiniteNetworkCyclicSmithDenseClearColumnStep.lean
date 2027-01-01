module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowStep
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseColumnAdd

/-!
# One source-paid dense pivot-row clearing operation

The program reads a pivot and another entry in the same physical row,
computes the canonical prime-power clearing scalar, and adds the pivot
column into the target column. The exact solution comparison uses the
matching invertible variable-label shear.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseClearColumnStep := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearColumnStep := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnStep
abbrev Row_finiteNetworkCyclicSmithDenseClearColumnStep := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep
abbrev Rows_finiteNetworkCyclicSmithDenseClearColumnStep := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearColumnStep
abbrev FiniteNetworkCyclicSmithDenseClearColumnStep.Control := prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep
open FiniteNetworkCyclicSmithDenseClearColumnStep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnStep.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnStep
noncomputable abbrev Input_finiteNetworkCyclicSmithDenseClearColumnStep :=
  prodBitEncoding Control DenseEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnStep.Output :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnStep DenseEncoding

/-- Semantic one-column operation and exact scalar transcript. -/
noncomputable def denseClearColumnAt
    (p exponent source target : ℕ)
    (system : DenseSystemWord) : ℕ × DenseSystemWord :=
  let row := system.2[source]?.getD ([], 0)
  let pivot := row.1[source]?.getD 0
  let entry := row.1[target]?.getD 0
  let scalar := primePowerClearScalar p exponent pivot entry
  (scalar, denseColumnAddSystem (p ^ exponent)
    scalar source target system)

/-- Standard TM2 retains the source matrix frame and pays for both
the source control words and the full output matrix. -/
noncomputable def denseClearColumnAtProgram (p exponent : ℕ) :
    Program ((ℕ × ℕ) × DenseSystemWord)
      (ℕ × DenseSystemWord) Input_finiteNetworkCyclicSmithDenseClearColumnStep Output := by
  let control : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearColumnStep Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearColumnStep DenseEncoding :=
    projectSecond Control DenseEncoding
  let source : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep).comp control
  let target : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep).comp control
  let rows : Program _ (List (List ℕ × ℕ)) Input_finiteNetworkCyclicSmithDenseClearColumnStep Rows_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnStep).comp system
  let sourceRow : Program _ (List ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearColumnStep Row_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (selectFramedListGetD Row_finiteNetworkCyclicSmithDenseClearColumnStep ([], 0)).comp
      (source.fanout rows)
  let coefficients : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDenseClearColumnStep NL_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep).comp sourceRow
  let pivot : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDenseClearColumnStep 0).comp
      (source.fanout coefficients)
  let entry : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDenseClearColumnStep 0).comp
      (target.fanout coefficients)
  let scalar : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnStep N_finiteNetworkCyclicSmithDenseClearColumnStep :=
    (primePowerClearScalarProgram p exponent).comp
      (pivot.fanout entry)
  let changed : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearColumnStep DenseEncoding :=
    (denseColumnAddSystemProgram (p ^ exponent)).comp
      (((scalar.fanout source).fanout target).fanout system)
  exact scalar.fanout changed

/-- Exact program output when both looked-up coefficients are
canonical physical entries of a valid dense system. -/
theorem denseClearColumnAtProgram_run
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsource : source < system.2.length)
    (hsourceColumn : source < system.1)
    (htargetColumn : target < system.1) :
    (denseClearColumnAtProgram p exponent).run
        ((source, target), system) =
      denseClearColumnAt p exponent source target system := by
  have hsourceRow := hvalid.2 system.2[source]
    (List.getElem_mem hsource)
  have hsourcePhysical : source < system.2[source].1.length := by
    rw [hsourceRow.1]
    exact hsourceColumn
  have htargetPhysical : target < system.2[source].1.length := by
    rw [hsourceRow.1]
    exact htargetColumn
  have hpivotBound : system.2[source].1[source] < p ^ exponent :=
    hsourceRow.2.2 _ (List.getElem_mem hsourcePhysical)
  have hentryBound : system.2[source].1[target] < p ^ exponent :=
    hsourceRow.2.2 _ (List.getElem_mem htargetPhysical)
  simp [denseClearColumnAtProgram, denseClearColumnAt,
    List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem hsourcePhysical,
    List.getElem?_eq_getElem htargetPhysical,
    primePowerClearScalarProgram_canonical p exponent _ _
      hpivotBound hentryBound]

/-- The source-paid column step retains canonical width. Its solution
word is transported by the checked forward shear. -/
theorem denseClearColumnAtProgram_valid_solution_iff
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsourceRow : source < system.2.length)
    (sourceIndex targetIndex : Fin system.1)
    (hsource : sourceIndex.val = source)
    (htarget : targetIndex.val = target)
    (hdistinct : sourceIndex ≠ targetIndex)
    (word : CanonicalLabelWord (p ^ exponent) system.1) :
    DenseSystemValid (p ^ exponent)
        ((denseClearColumnAtProgram p exponent).run
          ((source, target), system)).2 ∧
      (DenseSystemSolution (p ^ exponent)
          ((denseClearColumnAtProgram p exponent).run
            ((source, target), system)).2 word.val ↔
        DenseSystemSolution (p ^ exponent) system
          (columnForwardNumericWordEquiv (p ^ exponent)
            system.1 hvalid.1 sourceIndex targetIndex
            ((denseClearColumnAtProgram p exponent).run
              ((source, target), system)).1 hdistinct word).val) := by
  subst source
  subst target
  rw [denseClearColumnAtProgram_run p exponent
    sourceIndex.val targetIndex.val system hvalid hsourceRow
    sourceIndex.isLt targetIndex.isLt]
  exact ⟨denseColumnAddSystem_valid (p ^ exponent)
      (denseClearColumnAt p exponent sourceIndex.val
        targetIndex.val system).1 system hvalid
      sourceIndex targetIndex hdistinct,
    denseSystemSolution_columnAddSystem_iff (p ^ exponent)
      (denseClearColumnAt p exponent sourceIndex.val
        targetIndex.val system).1 system hvalid
      sourceIndex targetIndex hdistinct word⟩

/-- At the selected target column, the physical framed row printer
has the exact modular addition value. -/
theorem denseColumnAddRow_target_value
    (modulus scalar source target : ℕ)
    (row : List ℕ × ℕ)
    (hpositive : 0 < modulus)
    (hsource : source < row.1.length)
    (htarget : target < row.1.length) :
    (denseColumnAddRow modulus scalar source target row).1[target]?.getD
      0 =
        ((row.1[target] : ZMod modulus) +
          (scalar : ZMod modulus) * row.1[source]).val := by
  have hsourceGet := List.getElem?_eq_getElem hsource
  have htargetGet := List.getElem?_eq_getElem htarget
  have hprinted :
      (denseColumnAddRow modulus scalar source target row).1[target]?.getD
        0 =
        (row.1[target] + modulus -
          negatedScalar modulus scalar * row.1[source] % modulus) %
          modulus := by
    simp [denseColumnAddRow, columnBackwardFramedWord,
      List.getElem?_set_self htarget, hsourceGet, htargetGet]
  rw [hprinted, columnBackwardResidue_eq_val modulus
    (negatedScalar modulus scalar) row.1[target]
    row.1[source] hpositive,
    negatedScalar_cast modulus scalar hpositive]
  congr 1
  ring

/-- A common-factor entry in the selected pivot row clears exactly
in the source-paid output. -/
theorem denseClearColumnAtProgram_zero
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsourceRow : source < system.2.length)
    (hsourceColumn : source < system.2[source].1.length)
    (htargetColumn : target < system.2[source].1.length)
    (hpivotNonzero : system.2[source].1[source] ≠ 0)
    (hdiv : p ^ truncatedPVal p exponent
        system.2[source].1[source] ∣
      system.2[source].1[target]) :
    ((((denseClearColumnAtProgram p exponent).run
        ((source, target), system)).2.2[source]?.getD
          ([], 0)).1[target]?.getD 0) = 0 := by
  have hrowValid := hvalid.2 system.2[source]
    (List.getElem_mem hsourceRow)
  have hsourceWidth : source < system.1 := by
    rw [← hrowValid.1]
    exact hsourceColumn
  have htargetWidth : target < system.1 := by
    rw [← hrowValid.1]
    exact htargetColumn
  have hpivotBound : system.2[source].1[source] < p ^ exponent :=
    hrowValid.2.2 _ (List.getElem_mem hsourceColumn)
  have hclear := primePowerClearScalar_clears p exponent
    system.2[source].1[source] system.2[source].1[target]
      hp hexponent hpivotNonzero hpivotBound hdiv
  have hscalar : (denseClearColumnAt p exponent source target system).1 =
      primePowerClearScalar p exponent
        system.2[source].1[source] system.2[source].1[target] := by
    simp [denseClearColumnAt,
      List.getElem?_eq_getElem hsourceRow,
      List.getElem?_eq_getElem hsourceColumn,
      List.getElem?_eq_getElem htargetColumn]
  rw [denseClearColumnAtProgram_run p exponent source target
    system hvalid hsourceRow hsourceWidth htargetWidth]
  have houtput :
      (denseClearColumnAt p exponent source target system).2.2[source]?.getD
        ([], 0) =
      denseColumnAddRow (p ^ exponent)
        (denseClearColumnAt p exponent source target system).1
        source target system.2[source] := by
    simp [denseClearColumnAt, denseColumnAddSystem,
      List.getElem?_eq_getElem hsourceRow]
  rw [houtput]
  rw [denseColumnAddRow_target_value (p ^ exponent)
    (denseClearColumnAt p exponent source target system).1
    source target system.2[source] hvalid.1
    hsourceColumn htargetColumn]
  rw [hscalar, hclear]
  simp

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
