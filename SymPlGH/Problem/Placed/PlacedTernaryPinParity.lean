module

public import SymPlGH.Problem.Mixed.MixedCofacialNetwork
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip
public import SymPlGH.Problem.ReflectedTernarySeam
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import SymPlGH.Problem.Tied.TiedFourPortFourierDeterminants
public import SymPlGH.Problem.Four.FourPortSpinRotation
public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Tied.TiedGridProductMaps
public import SymPlGH.Problem.WeightedVertexStar
public import SymPlGH.Problem.Tied.TiedPortWalshAction
public import SymPlGH.Problem.Tied.TiedBinaryClassification
public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.Four.FourPortTernarySew

@[expose] public section

attribute [local simp] Function.swap

/-!
# Parity support of a pinned atomic ternary row

The binary Fourier translation of the pin determines the
three-port parity. Its tied unary factors are read in the
original tail coordinates after undoing the character shift.
-/

noncomputable section

namespace SymPlGH.IsingProbes.TiedBinaryFrame

open SymPlGH.MixedTriangles SymPlGH.TwoSorted SymPlGH.SheetSelector
open PlanarHom.Boolean (Cube xor)
open scoped Classical Matrix BigOperators

variable {K G : Type} [Field K] [CharZero K] {d : ℕ}
variable {group : Fin d → G}

end SymPlGH.IsingProbes.TiedBinaryFrame
