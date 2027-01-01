module

public import SymPlGH.Source.Fixed.FixedPairingPortOrder
public import SymPlGH.Source.CyclicPortShift

/-!
# Rebase one vertex in the same cyclic port order

The new row starts at the chosen old port. Every other row is
unchanged. The crossing relation transports at the selected row
and remains literal elsewhere.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Source

variable (code : ShapeCode) (v : Fin code.vertexCount) (start : Fin (code.arity v))

/-- Read the new local indices in the original numbering. -/
def cyclicPortCut : ∀ u, Equiv.Perm (Fin (code.arity u)) :=
  Function.update (fun _ => Equiv.refl _) v (cyclicPortShift start).symm

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source.FixedPortPairing

open SymPlGH.Diagram

variable {code : ShapeCode} (pairing : FixedPortPairing code)
  (site : Fin code.vertexCount) (start : Fin (code.arity site))

end SymPlGH.Source.FixedPortPairing
