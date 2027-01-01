module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithPrimePowerClearScalar
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSelectedAdd
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One source-paid dense pivot-column clearing operation

Two source indices select the pivot row and target row. The program
reads their coefficients at the pivot column, computes the canonical
prime-power clearing scalar, and applies one checked selected dense
row addition. The scalar is returned as an exact operation transcript.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseClearRowStep := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearRowStep := listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowStep
abbrev Row_finiteNetworkCyclicSmithDenseClearRowStep := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep
abbrev Rows_finiteNetworkCyclicSmithDenseClearRowStep := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearRowStep
abbrev FiniteNetworkCyclicSmithDenseClearRowStep.Control := prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep
open FiniteNetworkCyclicSmithDenseClearRowStep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowStep.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowStep
noncomputable abbrev Input_finiteNetworkCyclicSmithDenseClearRowStep :=
  prodBitEncoding Control DenseEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowStep.Output :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowStep DenseEncoding

/-- The literal source-paid row step and its scalar transcript. -/
noncomputable def denseClearRowAt
    (p exponent source target : ℕ)
    (system : DenseSystemWord) : ℕ × DenseSystemWord :=
  let pivot := (system.2[source]?.getD ([], 0)).1[source]?.getD 0
  let entry := (system.2[target]?.getD ([], 0)).1[source]?.getD 0
  let scalar := primePowerClearScalar p exponent pivot entry
  (scalar, denseSelectedAddSystem (p ^ exponent)
    scalar source target system)

/-- Standard TM2 reads each physical coefficient and writes one
complete fixed-width dense matrix. -/
noncomputable def denseClearRowAtProgram (p exponent : ℕ) :
    Program ((ℕ × ℕ) × DenseSystemWord)
      (ℕ × DenseSystemWord) Input_finiteNetworkCyclicSmithDenseClearRowStep Output := by
  let control : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearRowStep Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearRowStep DenseEncoding :=
    projectSecond Control DenseEncoding
  let source : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep).comp control
  let target : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep).comp control
  let rows : Program _ (List (List ℕ × ℕ)) Input_finiteNetworkCyclicSmithDenseClearRowStep Rows_finiteNetworkCyclicSmithDenseClearRowStep :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowStep).comp system
  let pivotRow : Program _ (List ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearRowStep Row_finiteNetworkCyclicSmithDenseClearRowStep :=
    (selectFramedListGetD Row_finiteNetworkCyclicSmithDenseClearRowStep ([], 0)).comp
      (source.fanout rows)
  let targetRow : Program _ (List ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearRowStep Row_finiteNetworkCyclicSmithDenseClearRowStep :=
    (selectFramedListGetD Row_finiteNetworkCyclicSmithDenseClearRowStep ([], 0)).comp
      (target.fanout rows)
  let pivotCoefficients : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDenseClearRowStep NL_finiteNetworkCyclicSmithDenseClearRowStep :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep).comp pivotRow
  let targetCoefficients : Program _ (List ℕ) Input_finiteNetworkCyclicSmithDenseClearRowStep NL_finiteNetworkCyclicSmithDenseClearRowStep :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep).comp targetRow
  let pivot : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDenseClearRowStep 0).comp
      (source.fanout pivotCoefficients)
  let entry : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDenseClearRowStep 0).comp
      (source.fanout targetCoefficients)
  let scalar : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearRowStep N_finiteNetworkCyclicSmithDenseClearRowStep :=
    (primePowerClearScalarProgram p exponent).comp
      (pivot.fanout entry)
  let changed : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearRowStep DenseEncoding :=
    (denseSelectedAddSystemProgram (p ^ exponent)).comp
      (((scalar.fanout source).fanout target).fanout system)
  exact scalar.fanout changed

/-- Exact output on canonical systems, where both table keys lie in
the compiled finite residue range. -/
theorem denseClearRowAtProgram_run
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsource : source < system.2.length)
    (htarget : target < system.2.length)
    (hcolumn : source < system.1) :
    (denseClearRowAtProgram p exponent).run
        ((source, target), system) =
      denseClearRowAt p exponent source target system := by
  have hsourceRow := hvalid.2 system.2[source]
    (List.getElem_mem hsource)
  have htargetRow := hvalid.2 system.2[target]
    (List.getElem_mem htarget)
  have hsourceColumn : source < system.2[source].1.length := by
    rw [hsourceRow.1]
    exact hcolumn
  have htargetColumn : source < system.2[target].1.length := by
    rw [htargetRow.1]
    exact hcolumn
  have hpivotBound : system.2[source].1[source] < p ^ exponent :=
    hsourceRow.2.2 _ (List.getElem_mem hsourceColumn)
  have hentryBound : system.2[target].1[source] < p ^ exponent :=
    htargetRow.2.2 _ (List.getElem_mem htargetColumn)
  simp [denseClearRowAtProgram, denseClearRowAt,
    List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem htarget,
    List.getElem?_eq_getElem hsourceColumn,
    List.getElem?_eq_getElem htargetColumn,
    primePowerClearScalarProgram_canonical p exponent _ _
      hpivotBound hentryBound]

/-- The selected output row is exactly one dense modular row
addition; every other row keeps its original frame. -/
theorem denseClearRowAt_targetRow
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hsource : source < system.2.length)
    (htarget : target < system.2.length) :
    (denseClearRowAt p exponent source target system).2.2[target]?.getD
        ([], 0) =
      denseAddRow (p ^ exponent)
        (denseClearRowAt p exponent source target system).1
        system.2[source] system.2[target] := by
  simp [denseClearRowAt, denseSelectedAddSystem,
    List.getElem?_mapIdx, List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem htarget]

/-- One physical coefficient after a dense row addition. -/
theorem denseAddRow_coefficient
    (modulus scalar column : ℕ)
    (pivot target : List ℕ × ℕ)
    (hpivot : column < pivot.1.length)
    (htarget : column < target.1.length) :
    (denseAddRow modulus scalar pivot target).1[column]?.getD 0 =
      denseAddValue modulus scalar
        pivot.1[column] target.1[column] := by
  simp [denseAddRow, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hpivot,
    List.getElem?_eq_getElem htarget]

/-- A common-factor target entry becomes zero in the printed row.
The other equations remain available through the solution theorem. -/
theorem denseClearRowAtProgram_zero
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsource : source < system.2.length)
    (htarget : target < system.2.length)
    (hcolumn : source < system.1)
    (hsourceColumn : source < system.2[source].1.length)
    (htargetColumn : source < system.2[target].1.length)
    (hpivotNonzero : system.2[source].1[source] ≠ 0)
    (hdiv : p ^ truncatedPVal p exponent
        system.2[source].1[source] ∣
      system.2[target].1[source]) :
    (((denseClearRowAtProgram p exponent).run
        ((source, target), system)).2.2[target]?.getD
          ([], 0)).1[source]?.getD 0 = 0 := by
  have hsourceRow := hvalid.2 system.2[source]
    (List.getElem_mem hsource)
  have htargetRow := hvalid.2 system.2[target]
    (List.getElem_mem htarget)
  have hpivotBound : system.2[source].1[source] < p ^ exponent :=
    hsourceRow.2.2 _ (List.getElem_mem hsourceColumn)
  have hclear := primePowerClearScalar_clears p exponent
    system.2[source].1[source] system.2[target].1[source]
      hp hexponent hpivotNonzero hpivotBound hdiv
  rw [denseClearRowAtProgram_run p exponent source target system
    hvalid hsource htarget hcolumn]
  rw [denseClearRowAt_targetRow p exponent source target system
    hsource htarget]
  rw [denseAddRow_coefficient (p ^ exponent)
    (denseClearRowAt p exponent source target system).1 source
    system.2[source] system.2[target]
    hsourceColumn htargetColumn]
  have hscalar : (denseClearRowAt p exponent source target system).1 =
      primePowerClearScalar p exponent
        system.2[source].1[source] system.2[target].1[source] := by
    simp [denseClearRowAt,
      List.getElem?_eq_getElem hsource,
      List.getElem?_eq_getElem htarget,
      List.getElem?_eq_getElem hsourceColumn,
      List.getElem?_eq_getElem htargetColumn]
  have hzeroCast :
      ((denseAddValue (p ^ exponent)
        (denseClearRowAt p exponent source target system).1
        system.2[source].1[source]
        system.2[target].1[source] : ℕ) :
          ZMod (p ^ exponent)) = 0 := by
    rw [denseAddValue_cast]
    rw [hscalar]
    exact hclear
  have hbound : denseAddValue (p ^ exponent)
      (denseClearRowAt p exponent source target system).1
      system.2[source].1[source] system.2[target].1[source] <
        p ^ exponent :=
    Nat.mod_lt _ hvalid.1
  have hcast := congrArg ZMod.val hzeroCast
  simp only [ZMod.val_natCast, ZMod.val_zero,
    Nat.mod_eq_of_lt hbound] at hcast
  exact hcast

/-- Canonical fixed width and all equations survive this selected
row update, with the same numeric labels. -/
theorem denseClearRowAtProgram_valid_solution_iff
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hsource : source < system.2.length)
    (hdistinct : source ≠ target)
    (htarget : target < system.2.length)
    (hcolumn : source < system.1)
    (labels : List ℕ) :
    DenseSystemValid (p ^ exponent)
        ((denseClearRowAtProgram p exponent).run
          ((source, target), system)).2 ∧
      (DenseSystemSolution (p ^ exponent)
          ((denseClearRowAtProgram p exponent).run
            ((source, target), system)).2 labels ↔
        DenseSystemSolution (p ^ exponent) system labels) := by
  rw [denseClearRowAtProgram_run p exponent source target system
    hvalid hsource htarget hcolumn]
  exact ⟨denseSelectedAddSystem_valid (p ^ exponent)
      (denseClearRowAt p exponent source target system).1
      source target system hvalid,
    by
      simpa [denseClearRowAt] using
        (denseSelectedAddSystemProgram_solution_iff
          (p ^ exponent)
          (denseClearRowAt p exponent source target system).1
          source target system labels hvalid hsource hdistinct)⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
