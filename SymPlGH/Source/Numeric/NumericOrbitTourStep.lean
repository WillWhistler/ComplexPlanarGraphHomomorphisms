module

public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanFold
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# One source-paid numeric orbit-tour step

The state retains a complete successor table, the current dart, and
the literal visited prefix. One physical unit marker appends the
current dart and moves to the table successor. The step is a standard
TM2 composition; a separate prefix bound will certify an arbitrary
source-length fold.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericOrbitTourStep.N := natBitEncoding
open NumericOrbitTourStep
abbrev NumericOrbitTourStep.LN := listBitEncoding N
abbrev NumericOrbitTourStep.StateEncoding := prodBitEncoding LN (prodBitEncoding N LN)

/-- One total orbit-tour update on a numeric successor table. -/
def numericOrbitTourStep
    (input : (List ℕ × (ℕ × List ℕ)) × Unit) :
    List ℕ × (ℕ × List ℕ) :=
  let table := input.1.1
  let current := input.1.2.1
  let visited := input.1.2.2
  (table, (table[current]?.getD 0, visited ++ [current]))

/-- The exact standard-TM2 update for one physical tour marker. -/
noncomputable def numericOrbitTourStepProgram :
    Program ((List ℕ × (ℕ × List ℕ)) × Unit)
      (List ℕ × (ℕ × List ℕ))
      (prodBitEncoding StateEncoding unitBitEncoding)
      StateEncoding := by
  let source : Program _ _ _ StateEncoding :=
    projectFirst StateEncoding unitBitEncoding
  let table : Program _ _ _ LN :=
    (projectFirst LN (prodBitEncoding N LN)).comp source
  let state : Program _ _ _ (prodBitEncoding N LN) :=
    (projectSecond LN (prodBitEncoding N LN)).comp source
  let current : Program _ _ _ N :=
    (projectFirst N LN).comp state
  let visited : Program _ _ _ LN :=
    (projectSecond N LN).comp state
  let successor : Program _ _ _ N :=
    (selectFramedListGetD N 0).comp (current.fanout table)
  let updated : Program _ _ _ LN :=
    (appendFramedList N).comp
      (visited.fanout ((singletonFramedList N).comp current))
  let nextState : Program _ _ _ (prodBitEncoding N LN) :=
    successor.fanout updated
  exact (table.fanout nextState).transport numericOrbitTourStep
    (by rintro ⟨⟨table, current, visited⟩, marker⟩; rfl)

/-- Running `numericOrbitTourStepProgram` on `(state, marker)` returns `numericOrbitTourStep
    (state, marker)`. -/
@[simp] theorem numericOrbitTourStepProgram_run
    (state : List ℕ × (ℕ × List ℕ)) (marker : Unit) :
    numericOrbitTourStepProgram.run (state, marker) =
      numericOrbitTourStep (state, marker) := rfl

end SymPlGH.Source
