module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53PhysicalPairFlip
/-!
# Determinant tests at a physical four-port join

Number the one-coordinate Fourier colours by two bits. The
scaled slice is exactly the paired Walsh conjugation, so its
parity determinants follow the placed two-leg contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K : Type} [Field K] [CharZero K]
variable {conjugate : K →+* K} {tables : Set (Matrix (Cube 1) (Cube 1) K)}

private def oneBit (b : Bool) : Cube 1 := fun _ => b

end SymPlGH.OrderedGraphDisk
