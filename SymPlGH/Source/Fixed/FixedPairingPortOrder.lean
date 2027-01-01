module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitchMeasure

/-!
# Local port reindexing of a paired shape

Reindexing the displayed port rows conjugates their local mate
tables. The underlying flags, physical edges, and boundary labels
are unchanged. Curve paths and their least representatives are
therefore the same.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

variable (code : ShapeCode)

/-- Change the indices of the port row at each vertex. -/
def reindexVertexPorts (order : ∀ v, Equiv.Perm (Fin (code.arity v))) : ShapeCode :=
  { code with portFlag := fun v i => code.portFlag v (order v i) }

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing by the inverse orders undoes a port reindexing. -/
theorem reindexVertexPorts_symm (order : ∀ v, Equiv.Perm (Fin (code.arity v))) :
    (code.reindexVertexPorts order).reindexVertexPorts (fun v => (order v).symm) = code := by
  cases code
  simp only [reindexVertexPorts]
  congr 1
  funext v i
  exact congrArg _ ((order v).apply_symm_apply i)

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source.FixedPortPairing

open SymPlGH.Diagram SymPlGH.Source.MarkedCurve

variable {code : ShapeCode} (pairing : FixedPortPairing code)
  (order : ∀ v, Equiv.Perm (Fin (code.arity v)))

set_option backward.isDefEq.respectTransparency false in
/-- Use the conjugated mate table at a reindexed port row. -/
def reindexVertexPorts : FixedPortPairing (code.reindexVertexPorts order) where
  mate v i := (order v).symm (pairing.mate v (order v i))
  mate_involutive v i := by
    change (order v).symm (pairing.mate v (order v ((order v).symm (pairing.mate v (order v i))))) = i
    rw [Equiv.apply_symm_apply,pairing.mate_involutive,Equiv.symm_apply_apply]
  mate_fixedPointFree v i := by
    intro equal
    apply pairing.mate_fixedPointFree v (order v i)
    have same := congrArg (order v) equal
    change order v ((order v).symm (pairing.mate v (order v i))) = order v i at same
    rwa [Equiv.apply_symm_apply] at same

variable (well : code.WellFormed)

end SymPlGH.Source.FixedPortPairing
