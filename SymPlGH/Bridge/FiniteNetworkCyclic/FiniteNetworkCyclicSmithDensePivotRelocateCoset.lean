module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseCosetColumnSwapContains
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocate

/-!
# Paired dense pivot relocation and coset coordinate swap

The source-paid minimum-valuation selector controls the matrix row
and column swaps. The same selected column swap is applied to the
coset offset and generators on the successful branch. The failed
branch copies both matrix and coset literally.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotRelocateCoset := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotRelocateCoset := listBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocateCoset
abbrev Row_finiteNetworkCyclicSmithDensePivotRelocateCoset := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset
abbrev Rows_finiteNetworkCyclicSmithDensePivotRelocateCoset := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotRelocateCoset
abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.Position := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset
open FiniteNetworkCyclicSmithDensePivotRelocateCoset
abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.Triple := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocateCoset Position
abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.Selection := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocateCoset Triple
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotRelocateCoset
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev Input_finiteNetworkCyclicSmithDensePivotRelocateCoset :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocateCoset PairEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotRelocateCoset.Output :=
  prodBitEncoding Selection PairEncoding

/-- One paired relocation result with an exact selection transcript. -/
noncomputable def densePivotRelocateCoset
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (ℕ × (ℕ × (ℕ × ℕ))) × (DenseSystemWord × CosetWord) :=
  let selection := (densePivotSelectProgram p exponent).run
    (start, system)
  (selection,
    (((densePivotRelocateProgram p exponent).run
      (start, system)).2,
      if selection.1 < exponent then
        swapCosetColumns selection.2.2.1 start coset
      else coset))

/-- Standard TM2 reads the complete paired source and reuses the
same selected column index in its matrix and coset writers. -/
noncomputable def densePivotRelocateCosetProgram
    (p exponent : ℕ) :
    Program (ℕ × (DenseSystemWord × CosetWord))
      ((ℕ × (ℕ × (ℕ × ℕ))) ×
        (DenseSystemWord × CosetWord)) Input_finiteNetworkCyclicSmithDensePivotRelocateCoset Output := by
  let start : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotRelocateCoset PairEncoding
  let pair : Program _ (DenseSystemWord × CosetWord)
      Input_finiteNetworkCyclicSmithDensePivotRelocateCoset PairEncoding := projectSecond N_finiteNetworkCyclicSmithDensePivotRelocateCoset PairEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocateCoset DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let coset : Program _ CosetWord Input_finiteNetworkCyclicSmithDensePivotRelocateCoset cosetEncoding :=
    (projectSecond DenseEncoding cosetEncoding).comp pair
  let selected : Program _ ((ℕ × (ℕ × (ℕ × ℕ))) ×
      DenseSystemWord) Input_finiteNetworkCyclicSmithDensePivotRelocateCoset
      (prodBitEncoding Selection DenseEncoding) :=
    (densePivotRelocateProgram p exponent).comp
      (start.fanout system)
  let selection : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      Input_finiteNetworkCyclicSmithDensePivotRelocateCoset Selection :=
    (projectFirst Selection DenseEncoding).comp selected
  let changedSystem : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocateCoset
      DenseEncoding :=
    (projectSecond Selection DenseEncoding).comp selected
  let valuation : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotRelocateCoset Triple).comp selection
  let position : Program _ (ℕ × (ℕ × ℕ)) Input_finiteNetworkCyclicSmithDensePivotRelocateCoset Triple :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotRelocateCoset Triple).comp selection
  let columnValue : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDensePivotRelocateCoset Position :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotRelocateCoset Position).comp position
  let column : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset).comp columnValue
  let changedCoset : Program _ CosetWord Input_finiteNetworkCyclicSmithDensePivotRelocateCoset cosetEncoding :=
    swapCosetColumnsProgram.comp
      (((column.fanout start).fanout coset))
  let found : Program _ Bool Input_finiteNetworkCyclicSmithDensePivotRelocateCoset boolBitEncoding :=
    lessThan.comp
      (valuation.fanout (constant Input_finiteNetworkCyclicSmithDensePivotRelocateCoset N_finiteNetworkCyclicSmithDensePivotRelocateCoset exponent))
  let chosenCoset : Program _ CosetWord Input_finiteNetworkCyclicSmithDensePivotRelocateCoset cosetEncoding :=
    (selectByBool cosetEncoding).comp
      (found.fanout (changedCoset.fanout coset))
  exact selection.fanout (changedSystem.fanout chosenCoset)

/-- The paired relocation program relocates the pivot and swaps the matching coset coordinates. -/
@[simp] theorem densePivotRelocateCosetProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset)) =
      densePivotRelocateCoset p exponent start system coset := by
  simp [densePivotRelocateCosetProgram,
    densePivotRelocateCoset, densePivotRelocateProgram_run,
    densePivotRelocate]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
