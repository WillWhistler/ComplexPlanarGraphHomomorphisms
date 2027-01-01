module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.TwoCurrentChartRestriction

/-!
# Restrict the sequential cable of an ordered old word

The two rails of the original host see each old factor in
order. The middle current chart is exactly the target of
the right factor and the source of the left factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {H G D : Type} [Fintype H] [Fintype G] [Fintype D] [DecidableEq D]

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

local notation "cable[" A "]" => mixedProbePassage A (oppositeProbePassage A)

end SymPlGH.CopyPartition
