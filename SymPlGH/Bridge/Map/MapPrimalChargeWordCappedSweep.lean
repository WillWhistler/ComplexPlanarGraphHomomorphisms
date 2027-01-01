module

public import SymPlGH.Bridge.Map.MapPrimalChargeWordIndexedSweep
public import SymPlGH.Source.Numeric.NumericChargeWordCappedSweepProgram
/-!
# Physical symbolic charge-word sweep

The costed marker client starts with one empty word per dart and runs
the capped physical round once per displayed marker. Each valid raw
prefix agrees with the mathematical indexed sweep, because the
physical cap never truncates a partial tree word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

end SymPlGH.Bridge
