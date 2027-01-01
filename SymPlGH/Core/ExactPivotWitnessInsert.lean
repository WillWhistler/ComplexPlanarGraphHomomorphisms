module

public import SymPlGH.Core.ExactPivotWitnessBasis
public import SymPlGH.Core.ExactPivotSampleInsert

/-!
# Executable insertion with sample-coordinate witnesses

The witnessed updater uses the same exact coordinate search as the
ordinary sample-basis updater. It retains both a genuine sample label
and the derived echelon row's computed weighted-list expression.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq F]

/-- Try to add an independent genuine sample while preserving exact
coordinates of every derived echelon row. -/
def WitnessedPivotSampleBasis.extend?
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : WitnessedPivotSampleBasis feature)
    (sample : A) :
    Option (WitnessedPivotSampleBasis feature) :=
  let remainder :=
    (witnessedPivotReduce basis.rows (feature sample)).1
  match firstNonzeroCertified? remainder coordinateOrder with
  | none => none
  | some pivot =>
      some (basis.extendAt feature sample pivot.1 pivot.2)

/-- Total witnessed insertion retains the old basis on a dependent
candidate. -/
def WitnessedPivotSampleBasis.insert
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : WitnessedPivotSampleBasis feature)
    (sample : A) : WitnessedPivotSampleBasis feature :=
  (basis.extend? feature coordinateOrder sample).getD basis

/-- Process a supplied list of genuine candidate labels in order. -/
def WitnessedPivotSampleBasis.insertMany
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : WitnessedPivotSampleBasis feature)
    (candidates : List A) : WitnessedPivotSampleBasis feature :=
  candidates.foldl
    (fun state sample => state.insert feature coordinateOrder sample)
    basis

end SymPlGH
