module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceReplayProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerRawPivot
public import SymPlGH.Bridge.Finite.FiniteGroupCopyRadicalSmithCountProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid diagonal coefficients from the Smith trace

The coefficient-kernel count needs the diagonal of the transformed
matrix, before inverse column replay. These machines read exactly that
physical matrix from the paid trace and print its diagonal
entries in coordinate order, including zero for a missing row.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := listBitEncoding N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.NLL := listBitEncoding NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
open FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram
abbrev Row_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
abbrev Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := listBitEncoding Row_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram PairEncoding
abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram) N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.TranscriptEncoding := listBitEncoding EntryEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram.TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding

/-- Read a diagonal numeric coefficient at one physical variable
index. A missing row or missing coefficient contributes zero. -/
noncomputable def denseDiagonalNumericEntryProgram :
    Program (List (List ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram) N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := by
  let input := prodBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
  let index : Program _ ℕ input N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
    projectSecond Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
  let rows : Program _ (List (List ℕ × ℕ)) input Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
    projectFirst Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
  let row : Program _ (List ℕ × ℕ) input Row_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
    (selectFramedListGetD Row_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram ([], 0)).comp
      (index.fanout rows)
  let coefficients : Program _ (List ℕ) input NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram).comp row
  exact (selectFramedListGetD N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram 0).comp
    (index.fanout coefficients)

/-- The diagonal entry program reads the diagonal entry of a row. -/
@[simp] theorem denseDiagonalNumericEntryProgram_run
    (rows : List (List ℕ × ℕ)) (index : ℕ) :
    denseDiagonalNumericEntryProgram.run (rows, index) =
      ((rows[index]?.getD ([], 0)).1[index]?.getD 0) := by
  simp [denseDiagonalNumericEntryProgram]

/-- Print one coefficient per declared variable from a dense matrix.
The unary width physically pays for the output frames. -/
noncomputable def denseDiagonalNumericProgram :
    Program DenseSystemWord (List ℕ)
      DenseEncoding NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := by
  let width : Program _ ℕ DenseEncoding unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
  let rows : Program _ (List (List ℕ × ℕ)) DenseEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
    projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram
  exact (retainedWordRow denseDiagonalNumericEntryProgram).comp
    (rows.fanout (unaryRange.comp width))

/-- The diagonal program lists the diagonal entries of a dense system. -/
@[simp] theorem denseDiagonalNumericProgram_run
    (system : DenseSystemWord) :
    denseDiagonalNumericProgram.run system =
      List.ofFn fun coordinate : Fin system.1 =>
        ((system.2[coordinate.val]?.getD ([], 0)).1).getD
          coordinate.val 0 := by
  simp [denseDiagonalNumericProgram, List.ofFn_eq_map,
    retainedWordRow_run, unaryRange_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

/-- The paid Smith trace followed by physical extraction of its
pre-replay diagonal coefficient row. -/
noncomputable def denseZeroSeedTraceDiagonalNumericProgram
    (p exponent : ℕ) :
    Program DenseSystemWord (List ℕ)
      DenseEncoding NL_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := by
  let input : Program _ DenseSystemWord
      DenseEncoding DenseEncoding :=
    Program.identity DenseEncoding
  let trace : Program _
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry)
      DenseEncoding TraceEncoding :=
    (densePivotTraceFoldProgram p exponent).comp
      (input.fanout denseZeroSeedCosetProgram)
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      DenseEncoding StateEncoding :=
    (projectFirst StateEncoding TranscriptEncoding).comp trace
  let pair : Program _ (DenseSystemWord × CosetWord)
      DenseEncoding PairEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram PairEncoding).comp state
  let matrix : Program _ DenseSystemWord
      DenseEncoding DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  exact denseDiagonalNumericProgram.comp matrix

/-- The traced diagonal program lists the diagonal after the pivot trace from the zero seed. -/
@[simp] theorem denseZeroSeedTraceDiagonalNumericProgram_run
    (p exponent : ℕ) (system : DenseSystemWord) :
    (denseZeroSeedTraceDiagonalNumericProgram p exponent).run
        system =
      denseDiagonalNumericProgram.run
        ((densePivotTraceFoldProgram p exponent).run
          (system, denseZeroSeedCosetProgram.run system)).1.2.1 := by
  simp [denseZeroSeedTraceDiagonalNumericProgram]

/-- The physical matrix retained by the source-paid Smith trace. -/
noncomputable def denseZeroSeedTraceMatrix
    (p exponent : ℕ) (system : DenseSystemWord) :
    DenseSystemWord :=
  ((densePivotTraceFoldProgram p exponent).run
    (system, denseZeroSeedCosetProgram.run system)).1.2.1

/-- The numeric diagonal coefficient at a typed variable position. -/
def denseNumericDiagonal
    (system : DenseSystemWord) (i : Fin system.1) : ℕ :=
  ((system.2[i.val]?.getD ([], 0)).1).getD i.val 0

/-- The diagonal entries of a valid dense system are below the modulus. -/
theorem denseNumericDiagonal_lt_of_valid
    (modulus : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (i : Fin system.1) :
    denseNumericDiagonal system i < modulus := by
  by_cases hrow : i.val < system.2.length
  · have hrowData := hvalid.2 system.2[i.val]
      (List.getElem_mem hrow)
    have hcolumn : i.val < system.2[i.val].1.length := by
      rw [hrowData.1]
      exact i.isLt
    simpa [denseNumericDiagonal,
      List.getElem?_eq_getElem hrow,
      List.getElem?_eq_getElem hcolumn] using
        hrowData.2.2 _ (List.getElem_mem hcolumn)
  · have hnone : system.2[i.val]? = none :=
      List.getElem?_eq_none (by omega)
    simpa [denseNumericDiagonal, hnone] using hvalid.1

/-- The physically read numeric diagonal agrees with the scalar
equation extractor on every valid dense matrix. -/
theorem denseNumericDiagonal_eq_equationAt
    (modulus : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (i : Fin system.1) :
    denseNumericDiagonal system i =
      (denseDiagonalEquationAt modulus hvalid.1 system i).1.val := by
  by_cases hrow : i.val < system.2.length
  · have hpresent :=
      (denseDiagonalEquationAt_present modulus hvalid.1
        system hvalid i hrow).1
    simpa [denseNumericDiagonal,
      List.getElem?_eq_getElem hrow] using hpresent.symm
  · have hmissing := denseDiagonalEquationAt_missing
      modulus hvalid.1 system i (Nat.le_of_not_gt hrow)
    have hnone : system.2[i.val]? = none :=
      List.getElem?_eq_none (by omega)
    simp [denseNumericDiagonal, hmissing, hnone]

/-- The matrix read from the canonical trace retains valid
fixed-modulus rows. -/
theorem denseZeroSeedTraceMatrix_valid
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    DenseSystemValid (p ^ exponent)
      (denseZeroSeedTraceMatrix p exponent system) := by
  let seed := denseZeroSeedCosetProgram.run system
  have hseed := denseZeroSeedCosetProgram_valid
    (p ^ exponent) system (pow_pos hp.pos exponent)
  have hfold := densePivotFoldProgram_diagonalProfile
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  have hmatrix := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  change DenseSystemValid (p ^ exponent)
    (((densePivotTraceFoldProgram p exponent).run
      (system, seed)).1.2.1)
  rw [hmatrix]
  exact hfold.1

/-- The same source-paid trace makes the retained matrix a physical
diagonal-support system. -/
theorem denseZeroSeedTraceMatrix_diagonalProfile
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    DenseDiagonalProfile
      (denseZeroSeedTraceMatrix p exponent system) := by
  let seed := denseZeroSeedCosetProgram.run system
  have hseed := denseZeroSeedCosetProgram_valid
    (p ^ exponent) system (pow_pos hp.pos exponent)
  have hfold := densePivotFoldProgram_diagonalProfile
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  have hmatrix := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  change DenseDiagonalProfile
    (((densePivotTraceFoldProgram p exponent).run
      (system, seed)).1.2.1)
  rw [hmatrix]
  exact hfold.2

/-- Smith row and column controls preserve the matrix's declared
variable width. -/
theorem denseZeroSeedTraceMatrix_width
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    (denseZeroSeedTraceMatrix p exponent system).1 =
      system.1 := by
  let seed := denseZeroSeedCosetProgram.run system
  have hseed := denseZeroSeedCosetProgram_valid
    (p ^ exponent) system (pow_pos hp.pos exponent)
  have hmatrix := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  have hfold := densePivotFoldProgram_run
    p exponent system seed hp hexponent hvalid
      hseed.2 hseed.1
  have hinvariants := densePivotFoldState_invariants
    p exponent (min system.1 system.2.length)
    system seed hp hexponent hvalid hseed.2 hseed.1
    (le_refl _)
  change (((densePivotTraceFoldProgram p exponent).run
    (system, seed)).1.2.1).1 = system.1
  rw [hmatrix, hfold]
  exact hinvariants.2.2.2.1

/-- Count the coordinate kernel of the transformed diagonal matrix,
using the coefficients physically printed from the paid Smith trace. -/
noncomputable def denseZeroSeedTraceDiagonalKernelCountProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program DenseSystemWord ℕ DenseEncoding N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt hpositive⟩
  exact (diagonalKernelCountProgram (p ^ exponent)).comp
    (denseZeroSeedTraceDiagonalNumericProgram p exponent)

/-- The kernel count program computes the kernel size from the traced diagonal. -/
@[simp] theorem denseZeroSeedTraceDiagonalKernelCountProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) :
    (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
      hpositive).run system =
      letI : NeZero (p ^ exponent) :=
        ⟨Nat.ne_of_gt hpositive⟩
      (diagonalKernelCountProgram (p ^ exponent)).run
        ((denseZeroSeedTraceDiagonalNumericProgram
          p exponent).run system) := by
  simp only [denseZeroSeedTraceDiagonalKernelCountProgram,
    Program.comp_run]

/-- The raw square Gram table has a complete source-paid Smith
preimage count: dense zero-target adaptation, physical pivot trace,
diagonal extraction, fixed-modulus kernel factors, and binary product. -/
noncomputable def primePowerGramSmithPreimageCountProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicSmithDenseTraceDiagonalCountProgram :=
  (denseZeroSeedTraceDiagonalKernelCountProgram
    p exponent hpositive).comp
      rawPrimePowerGramDenseSystemProgram

/-- The prime power preimage count program computes the number of preimages under the Gram map. -/
@[simp] theorem primePowerGramSmithPreimageCountProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (rows : List (List ℕ)) :
    (primePowerGramSmithPreimageCountProgram p exponent
      hpositive).run rows =
      (denseZeroSeedTraceDiagonalKernelCountProgram
        p exponent hpositive).run
          (rawPrimePowerGramDenseSystem rows) := by
  simp [primePowerGramSmithPreimageCountProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
