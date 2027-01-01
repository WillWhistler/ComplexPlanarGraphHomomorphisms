module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotAdvance

/-!
# One source-paid dense Smith pivot step

The selected active row and column are relocated together with the
coset coordinates. A successful selection then runs the source-paid
row suffix sweep followed by the paired column/coset suffix sweep.
The no-pivot branch returns the original matrix and coset literally.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotStepProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotStepProgram := listBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram
abbrev Row_finiteNetworkCyclicSmithDensePivotStepProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram
abbrev Rows_finiteNetworkCyclicSmithDensePivotStepProgram := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotStepProgram
abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.Position := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram
open FiniteNetworkCyclicSmithDensePivotStepProgram
abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.Triple := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram Position
abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.Selection := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram Triple
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotStepProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.MatrixState :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram DenseEncoding
noncomputable abbrev State_finiteNetworkCyclicSmithDensePivotStepProgram :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepProgram.Output :=
  prodBitEncoding Selection PairEncoding

/-- Drop the cap and retained pivot control from a capped thread
result without changing its payload bytes. -/
noncomputable def denseDropCappedState
    {Payload : Type} (payloadEncoding : BitEncoding Payload) :
    Program (ℕ × (ℕ × Payload)) Payload
      (cappedThreadStateEncoding
        (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram payloadEncoding))
      payloadEncoding :=
  (projectSecond N_finiteNetworkCyclicSmithDensePivotStepProgram payloadEncoding).comp
    (projectSecond unaryNatBitEncoding
      (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepProgram payloadEncoding))

/-- Dropping the cap and control returns the payload. -/
@[simp] theorem denseDropCappedState_run
    {Payload : Type} (payloadEncoding : BitEncoding Payload)
    (cap control : ℕ) (payload : Payload) :
    (denseDropCappedState payloadEncoding).run
      (cap, (control, payload)) = payload := rfl

/-- Dropping the cap and control returns the payload component of the input. -/
@[simp] theorem denseDropCappedState_run_input
    {Payload : Type} (payloadEncoding : BitEncoding Payload)
    (input : ℕ × (ℕ × Payload)) :
    (denseDropCappedState payloadEncoding).run input =
      input.2.2 := by
  cases input with
  | mk cap state =>
    cases state
    rfl

/-- Relocation followed by both source-paid physical clearing sweeps,
with the final matrix/coset pair as output. -/
noncomputable def densePivotSuccessfulProgram
    (p exponent : ℕ) :
    Program (ℕ × (DenseSystemWord × CosetWord))
      (DenseSystemWord × CosetWord) State_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding := by
  let start : Program _ ℕ State_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding
  let relocated : Program _ ((ℕ × (ℕ × (ℕ × ℕ))) ×
      (DenseSystemWord × CosetWord)) State_finiteNetworkCyclicSmithDensePivotStepProgram Output :=
    densePivotRelocateCosetProgram p exponent
  let relocatedPair : Program _ (DenseSystemWord × CosetWord)
      State_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding :=
    (projectSecond Selection PairEncoding).comp relocated
  let relocatedSystem : Program _ DenseSystemWord State_finiteNetworkCyclicSmithDensePivotStepProgram
      DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp relocatedPair
  let relocatedCoset : Program _ CosetWord State_finiteNetworkCyclicSmithDensePivotStepProgram
      cosetEncoding :=
    (projectSecond DenseEncoding cosetEncoding).comp relocatedPair
  let rowResult : Program _ (ℕ × (ℕ × DenseSystemWord))
      State_finiteNetworkCyclicSmithDensePivotStepProgram (cappedThreadStateEncoding MatrixState) :=
    (denseClearRowSuffixProgram p exponent).comp
      (start.fanout relocatedSystem)
  let rowSystem : Program _ DenseSystemWord State_finiteNetworkCyclicSmithDensePivotStepProgram DenseEncoding :=
    (denseDropCappedState DenseEncoding).comp rowResult
  let columnResult : Program _
      (ℕ × (ℕ × (DenseSystemWord × CosetWord)))
      State_finiteNetworkCyclicSmithDensePivotStepProgram (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDensePivotStepProgram) :=
    (denseClearColumnSuffixProgram p exponent).comp
      (start.fanout (rowSystem.fanout relocatedCoset))
  exact (denseDropCappedState PairEncoding).comp columnResult

/-- Exact result of the successful branch in the two sweep
programs' native output coordinates. -/
theorem densePivotSuccessfulProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (densePivotSuccessfulProgram p exponent).run
        (start, (system, coset)) =
      let relocated := (densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))
      ((denseClearColumnSuffixProgram p exponent).run
        (start, (((denseClearRowSuffixProgram p exponent).run
          (start, relocated.2.1)).2.2, relocated.2.2))).2.2 := by
  simp [densePivotSuccessfulProgram]

/-- The exact mathematical result of one pivot step, including the
selector transcript and the no-pivot identity branch. -/
noncomputable def densePivotStep
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (ℕ × (ℕ × (ℕ × ℕ))) × (DenseSystemWord × CosetWord) :=
  let relocated := (densePivotRelocateCosetProgram p exponent).run
    (start, (system, coset))
  (relocated.1,
    if relocated.1.1 < exponent then
      (densePivotSuccessfulProgram p exponent).run
        (start, (system, coset))
    else (system, coset))

/-- A standard TM2 composes selection, relocation, both physical
suffix sweeps, and the exact no-pivot branch. -/
noncomputable def densePivotStepProgram
    (p exponent : ℕ) :
    Program (ℕ × (DenseSystemWord × CosetWord))
      ((ℕ × (ℕ × (ℕ × ℕ))) ×
        (DenseSystemWord × CosetWord)) State_finiteNetworkCyclicSmithDensePivotStepProgram Output := by
  let start : Program _ ℕ State_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding
  let pair : Program _ (DenseSystemWord × CosetWord)
      State_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding := projectSecond N_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding
  let relocated : Program _ ((ℕ × (ℕ × (ℕ × ℕ))) ×
      (DenseSystemWord × CosetWord)) State_finiteNetworkCyclicSmithDensePivotStepProgram Output :=
    densePivotRelocateCosetProgram p exponent
  let selection : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      State_finiteNetworkCyclicSmithDensePivotStepProgram Selection :=
    (projectFirst Selection PairEncoding).comp relocated
  let changedPair : Program _ (DenseSystemWord × CosetWord)
      State_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding :=
    densePivotSuccessfulProgram p exponent
  let valuation : Program _ ℕ State_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotStepProgram Triple).comp selection
  let found : Program _ Bool State_finiteNetworkCyclicSmithDensePivotStepProgram boolBitEncoding :=
    lessThan.comp
      (valuation.fanout (constant State_finiteNetworkCyclicSmithDensePivotStepProgram N_finiteNetworkCyclicSmithDensePivotStepProgram exponent))
  let chosenPair : Program _ (DenseSystemWord × CosetWord)
      State_finiteNetworkCyclicSmithDensePivotStepProgram PairEncoding :=
    (selectByBool PairEncoding).comp
      (found.fanout (changedPair.fanout pair))
  exact selection.fanout chosenPair

/-- The pivot step program computes one pivot step. -/
@[simp] theorem densePivotStepProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (densePivotStepProgram p exponent).run
        (start, (system, coset)) =
      densePivotStep p exponent start system coset := by
  simp [densePivotStepProgram, densePivotStep]

/-- The strict-minimum branch has the literal relocation, row
sweep, and paired column sweep result. -/
theorem densePivotStepProgram_success_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let relocated := (densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))
    ((densePivotStepProgram p exponent).run
      (start, (system, coset))).2 =
      ((denseClearColumnSuffixProgram p exponent).run
        (start, (((denseClearRowSuffixProgram p exponent).run
          (start, relocated.2.1)).2.2, relocated.2.2))).2.2 := by
  rw [densePivotStepProgram_run]
  unfold densePivotStep
  have hselection :
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).1.1 =
      ((densePivotSelectProgram p exponent).run
        (start, system)).1 := by
    rw [densePivotRelocateCosetProgram_run]
    rfl
  change (if ((densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))).1.1 < exponent then
        (densePivotSuccessfulProgram p exponent).run
          (start, (system, coset))
      else (system, coset)) = _
  rw [hselection, ite_eq_left hfound]
  exact densePivotSuccessfulProgram_run p exponent start
    system coset

/-- The no-pivot branch returns the original paired word literally. -/
theorem densePivotStepProgram_no_pivot
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hnone : ¬ ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    ((densePivotStepProgram p exponent).run
      (start, (system, coset))).2 = (system, coset) := by
  rw [densePivotStepProgram_run]
  unfold densePivotStep
  have hselection :
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).1.1 =
      ((densePivotSelectProgram p exponent).run
        (start, system)).1 := by
    rw [densePivotRelocateCosetProgram_run]
    rfl
  change (if ((densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))).1.1 < exponent then
        (densePivotSuccessfulProgram p exponent).run
          (start, (system, coset))
      else (system, coset)) = _
  rw [hselection, ite_eq_right hnone]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
