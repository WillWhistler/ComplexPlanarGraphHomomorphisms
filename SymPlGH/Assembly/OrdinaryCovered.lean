module

public import SymPlGH.Assembly.OuterJoin
public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinarySkel

/-!
# Completeness and coverage of the ordinary branch

See Section 43.

The ordinary rows are complete with the size bound `ordSize pairNorm ordInts` (`ordinaryRows_completeB`): the listed
data of the branch at the mixed replica of every normal form (`ordinarySkelSupply_ordInts`) give the detector data
at every normal form, hence bounded completeness (`ordinary_branchCompleteC_of_replica`), at the computable integers
`ordInts` whose bound `q` is `ordQ`. This is the input `hord` of `statements_of_frontier`. The shapes of size at most
the bound cover the branch (`ordinaryOddCovered`, by `ordinaryOddCovered_of_completeB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.Decision.Bounded SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch

/-- **Bounded completeness of the ordinary rows** (Theorem 43.9) with the size bound
`ordSize pairNorm ordInts`: the input `hord` of `statements_of_frontier`. -/
theorem ordinaryRows_completeB :
    BranchCompleteB (fun _ => ofBranchSpec ordinaryRows (ordSize pairNorm ordInts)
      (ordSize_computable pairNorm_computable ordInts_computable)) .ordinaryOdd :=
  ordinary_branchCompleteC_of_replica (sps := fun _ => ordinaryRows) ordInts ordInts_computable
    (fun _ => le_rfl) rfl (ordinarySkelSupply_ordInts rfl)

/-- **Coverage of the ordinary branch** (Theorem 43.9): the shapes of size at most the bound of the ordinary
rows (`ordinaryOddCovered_of_completeB`, `ordinaryRows_completeB`). -/
theorem ordinaryOddCovered : OrdinaryOddCovered :=
  ordinaryOddCovered_of_completeB ordinaryRows_completeB

end SymPlGH.Assembly.OuterJoin
