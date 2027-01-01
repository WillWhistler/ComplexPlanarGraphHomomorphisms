module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalQuery
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Finite physical representation of an optional witness-query table

Every query on `Fin n × Fin d` has a canonical parallel-list
representation. A defined query stores its full tuple; an undefined
query stores an invalid-length row. This is a finite representation
theorem, not a source-paid constructor for the Cai–Chen witness table.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- All typed coordinate/value keys in a fixed row-major order. -/
def allMalTsevWitnessKeys (n d : ℕ) : List (ℕ × Fin d) :=
  (List.finRange n).flatMap fun index =>
    (List.finRange d).map fun value => (index.val, value)

/-- The canonical table has one key for each typed coordinate/value
pair. In particular, its number of records is linear in the arity for
fixed domain size. -/
theorem allMalTsevWitnessKeys_length (n d : ℕ) :
    (allMalTsevWitnessKeys n d).length = n * d := by
  simp [allMalTsevWitnessKeys, List.length_flatMap]

end SymPlGH.Complexity.Structured
