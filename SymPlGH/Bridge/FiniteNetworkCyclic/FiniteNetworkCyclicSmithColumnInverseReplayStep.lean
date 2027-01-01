module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardCosetProgramExact
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseCosetColumnSwapContains
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Inverse replay of one Smith column operation

A Boolean-tagged source entry records either a column swap or a
column shear. The shear scalar and both indices are printed in the
entry. Replaying entries in reverse matrix-operation order transports
a coset in diagonal coordinates back to the original coordinates.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithColumnInverseReplayStep := natBitEncoding
abbrev FiniteNetworkCyclicSmithColumnInverseReplayStep.NumericControl :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep N_finiteNetworkCyclicSmithColumnInverseReplayStep) N_finiteNetworkCyclicSmithColumnInverseReplayStep
open FiniteNetworkCyclicSmithColumnInverseReplayStep
abbrev FiniteNetworkCyclicSmithColumnInverseReplayStep.EntryEncoding :=
  prodBitEncoding boolBitEncoding NumericControl
noncomputable abbrev FiniteNetworkCyclicSmithColumnInverseReplayStep.InputEncoding :=
  prodBitEncoding cosetEncoding EntryEncoding

/-- `true` means swap. A `false` entry applies the forward shear
with the displayed scalar. The scalar in a swap entry is ignored. -/
noncomputable def inverseColumnReplayStep (modulus : ℕ)
    (coset : CosetWord)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) : CosetWord :=
  if entry.1 then
    swapCosetColumns entry.2.1.2 entry.2.2 coset
  else
    (cyclicColumnForwardCosetProgram modulus).run (entry.2, coset)

/-- One physical, polynomial-time inverse transcript step. -/
noncomputable def inverseColumnReplayStepProgram (modulus : ℕ) :
    Program (CosetWord × (Bool × ((ℕ × ℕ) × ℕ))) CosetWord
      InputEncoding cosetEncoding := by
  let state : Program _ CosetWord InputEncoding cosetEncoding :=
    projectFirst cosetEncoding EntryEncoding
  let entry : Program _ (Bool × ((ℕ × ℕ) × ℕ))
      InputEncoding EntryEncoding :=
    projectSecond cosetEncoding EntryEncoding
  let tag : Program _ Bool InputEncoding boolBitEncoding :=
    (projectFirst boolBitEncoding NumericControl).comp entry
  let control : Program _ ((ℕ × ℕ) × ℕ)
      InputEncoding NumericControl :=
    (projectSecond boolBitEncoding NumericControl).comp entry
  let scalarSource : Program _ (ℕ × ℕ)
      InputEncoding (prodBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep N_finiteNetworkCyclicSmithColumnInverseReplayStep) :=
    (projectFirst (prodBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep N_finiteNetworkCyclicSmithColumnInverseReplayStep) N_finiteNetworkCyclicSmithColumnInverseReplayStep).comp control
  let source : Program _ ℕ InputEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep :=
    (projectSecond N_finiteNetworkCyclicSmithColumnInverseReplayStep N_finiteNetworkCyclicSmithColumnInverseReplayStep).comp scalarSource
  let target : Program _ ℕ InputEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep :=
    (projectSecond (prodBitEncoding N_finiteNetworkCyclicSmithColumnInverseReplayStep N_finiteNetworkCyclicSmithColumnInverseReplayStep) N_finiteNetworkCyclicSmithColumnInverseReplayStep).comp control
  let swapped : Program _ CosetWord InputEncoding cosetEncoding :=
    swapCosetColumnsProgram.comp
      ((source.fanout target).fanout state)
  let sheared : Program _ CosetWord InputEncoding cosetEncoding :=
    (cyclicColumnForwardCosetProgram modulus).comp
      (control.fanout state)
  exact (selectByBool cosetEncoding).comp
    (tag.fanout (swapped.fanout sheared))

/-- The inverse replay step program undoes one recorded column operation on a coset. -/
@[simp] theorem inverseColumnReplayStepProgram_run
    (modulus : ℕ) (coset : CosetWord)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) :
    (inverseColumnReplayStepProgram modulus).run (coset, entry) =
      inverseColumnReplayStep modulus coset entry := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  simp [inverseColumnReplayStepProgram, inverseColumnReplayStep]

/-- A valid input coset remains canonical for a well-formed
operation on two distinct in-range columns. -/
theorem inverseColumnReplayStep_valid
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (tag : Bool) (scalar : ℕ)
    (source target : Fin coset.1)
    (hdistinct : source ≠ target) :
    CosetValid modulus
      (inverseColumnReplayStep modulus coset
        (tag, ((scalar, source.val), target.val))) := by
  by_cases htag : tag
  · simp only [inverseColumnReplayStep, htag, ↓reduceIte]
    exact swapCosetColumns_valid modulus source.val target.val
      coset hvalid source.isLt target.isLt
  · simp only [inverseColumnReplayStep, htag]
    rw [cyclicColumnForwardCosetProgram_run_eq modulus scalar
      coset hvalid source target hdistinct]
    exact columnBackwardCoset_valid modulus coset hvalid
      source target (-(scalar : ZMod modulus)) hdistinct

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
