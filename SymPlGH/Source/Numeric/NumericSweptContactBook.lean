module

public import SymPlGH.Source.Numeric.NumericSweptWireContactChain

/-!
# Install the chronological rows of all original wires

Completed wires are preserved when the next row starts at an
untouched original pair. The flattened job list reads each gate
address exactly once.
-/

@[expose] public section

namespace SymPlGH.Source

/-- Install one original wire row with its supplied start flag. -/
def numericSweptWireInstall (state : NumericSweptWireContactState) (row : NumericSweptWireContactRow) :
    NumericSweptWireContactState :=
  (numericSweptWireJobs row).foldl numericSweptWireContactStep state

/-- Install the whole finite set of original wire rows. -/
def numericSweptContactFold (state : NumericSweptWireContactState) (rows : List NumericSweptWireContactRow) :
    NumericSweptWireContactState :=
  rows.foldl numericSweptWireInstall state

/-- Folding all jobs uses exactly the same original-wire
continuation as the fold over rows. -/
theorem numericSweptContactFold_eq_jobs (state : NumericSweptWireContactState)
    (rows : List NumericSweptWireContactRow) :
    numericSweptContactFold state rows =
      (numericSweptContactJobs rows).foldl numericSweptWireContactStep state := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih =>
    simpa only [numericSweptContactFold,numericSweptContactJobs,List.map_cons,List.flatten_cons,
      List.foldl_append,List.foldl_cons,numericSweptWireInstall] using
      ih (numericSweptWireInstall state row)

/-- Folding the contact step over jobs adds two entries per job to each table. -/
theorem numericSweptContactJobs_fold_lengths
    (state : NumericSweptWireContactState) (jobs : List NumericSweptWireContactJob) :
    let after := jobs.foldl numericSweptWireContactStep state
    after.1.1.length = state.1.1.length + 2*jobs.length ∧
      after.1.2.length = state.1.2.length + 2*jobs.length := by
  induction jobs generalizing state with
  | nil => simp
  | cons j jobs ih =>
    obtain ⟨rot,mate⟩ := ih (numericSweptWireContactStep state j)
    obtain ⟨oneRot,oneMate,_⟩ := numericSweptWireContactStep_lengths state j
    simp only [List.foldl_cons,List.length_cons]
    exact ⟨by omega,by omega⟩

end SymPlGH.Source
