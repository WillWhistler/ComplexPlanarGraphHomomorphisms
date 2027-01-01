module

public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Core.ExactPivotWitnessInsert

/-!
# Total insertion for the bounded-witness sample basis

The compact basis runs the same exact nonzero-coordinate test as the
ordinary witnessed basis, but normalizes each successful row witness
before storing it. The sample-span and provenance laws are preserved.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq F] [DecidableEq A]

/-- Try to extend the basis by a sample: return the extended basis if the sample's feature vector
    is independent of the current rows. -/
def CompactPivotSampleBasis.extend?
    (feature : A → I → F)
    (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature)
    (sample : A) : Option (CompactPivotSampleBasis feature) :=
  let remainder :=
    (witnessedPivotReduce state.basis.rows (feature sample)).1
  match firstNonzeroCertified? remainder coordinateOrder with
  | none => none
  | some pivot =>
      some (state.extendAt feature sample pivot.1 pivot.2)

/-- Insert a sample if it extends the basis, and otherwise keep the basis. -/
def CompactPivotSampleBasis.insert
    (feature : A → I → F)
    (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature)
    (sample : A) : CompactPivotSampleBasis feature :=
  (state.extend? feature coordinateOrder sample).getD state

/-- Insert a list of candidates in order. -/
def CompactPivotSampleBasis.insertMany
    (feature : A → I → F)
    (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature)
    (candidates : List A) : CompactPivotSampleBasis feature :=
  candidates.foldl
    (fun current sample =>
      current.insert feature coordinateOrder sample) state

end SymPlGH
