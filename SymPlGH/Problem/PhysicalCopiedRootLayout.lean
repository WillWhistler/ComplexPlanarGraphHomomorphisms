module

public import SymPlGH.Problem.CopiedRootLayout

/-!
# Interpret a printed COPY layout in its original contour

The decoder bindings and routed strips are read at the selected
physical ports. The read uses the shore of the removed root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- The physical decoder names on the based COPY contour. -/
def copiedRootDecoderNames (root : List DecoratedRootSlot) (site : CheckerboardSocketPair) : List ℕ :=
  (((degreeTwoPhysicalVisitsProgram physicalRootPortBits).run (root,(false,site.1))).filter Prod.fst).map Prod.snd

end SymPlGH.Record
