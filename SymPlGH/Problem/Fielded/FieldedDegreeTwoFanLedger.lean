module

public import SymPlGH.Problem.Degree.DegreeTwoLedgerProgram
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Pay for the whole degree-two COPY fan

The correction uses the physical visit word of the decorated COPY
tree, including its fringe leaves. The first visit supplies the
anchoring colour for the open comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Matrix Classical

variable {G Site : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable (siteBits : BitEncoding Site)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "FanBits" => listBitEncoding siteBits
local notation "Scales" => prodBitEncoding L L

/-- Preserve the emitted physical visit row and charge one copy
of the passage scale for each of its entries. -/
def degreeTwoFanLedgerProgram :
    Program (List Site × (E × E)) (List Site × E) (prodBitEncoding FanBits Scales) (prodBitEncoding FanBits L) :=
  let visits := projectFirst FanBits Scales
  let count := (lengthFramedList siteBits).comp visits
  let adjust := degreeTwoLedgerCorrectionProgram.comp ((projectSecond FanBits Scales).fanout count)
  visits.fanout adjust

end SymPlGH.Record
