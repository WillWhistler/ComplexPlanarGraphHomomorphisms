module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Ordered.OrderedDiskConjugation
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing

/-!
# The exact Fourier read of an actual Gram seam

The first ports of two disks supply the binary row and column.
All other ports are sewn in matching order. A conjugated second
disk gives the Hermitian row pairing with the exact Fourier scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K : Type} [Field K] {d n : ℕ}
variable {conjugate : K →+* K} {tables : Set (Matrix (Cube d) (Cube d) K)}

private abbrev colourCount (d : ℕ) : K := (2 : K)^d

end SymPlGH.OrderedGraphDisk
