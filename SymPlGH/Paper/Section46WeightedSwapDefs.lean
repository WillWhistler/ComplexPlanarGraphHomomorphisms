module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Majorana

/-! # Exchange of the two factors in the tensor square -/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

/-- Matrix of the map exchanging the two factors. -/
def flipMatrix (I : Type) [DecidableEq I] : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

end SymPlGH.Paper.MatchgateCycles.Weighted
