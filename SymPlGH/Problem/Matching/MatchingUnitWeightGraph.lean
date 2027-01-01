module

public import SymPlGH.Problem.Matching.MatchingUnitWeights
public import SymPlGH.Algorithm.Pfaffian.MatchingGeometryCongruence

/-!
# Supported matching edges have unit weight after palette unitization

Loop rows remain zero-weight placeholders. A row with nonzero original
graph weight is therefore non-loop, and its unitized graph weight is one.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- In a well-formed code, the label of every right row is less than the number of weights. -/
theorem rightRow_label_lt_weights_length
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    (code.right.get row).label < weights.length := by
  have hvalid := hcode.2.1 (code.right.get row)
    (List.get_mem code.right row)
  simpa only [palette, List.length_map] using hvalid.1

end SymPlGH.Problem.Matching
