module

public import SymPlGH.Core.SignedPermutationMatrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import SymPlGH.Problem.Tied.TiedFourPortFourierDeterminants
public import SymPlGH.Problem.Four.FourPortSpinRotation
public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Tied.TiedGridProductMaps
public import SymPlGH.Problem.WeightedVertexStar
public import SymPlGH.Problem.Tied.TiedPortWalshAction
public import SymPlGH.Problem.CliffordPairActions
public import SymPlGH.Problem.Four.FourPortAdjointSpan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Module
/-!
# Exact normalized Cayley letters on the four-port disk

For a phase use the identity and direction coefficients as the two
entries. For a pair use their sum and difference. This places the
normalized letter with an independent parameter on every tie group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical Matrix

/-- The phase at one port or the pair around one cyclic adjacency. -/
inductive FourPortAxis
  | phase (port : Fin 4)
  | pair (port : Fin 4)

/-- The direction matrix of an axis. -/
def FourPortAxis.direction (K : Type) [Field K] : FourPortAxis → Matrix (Cube 4) (Cube 4) K
  | .phase i => fourPortPhaseDirection i
  | .pair i => pairFlipMatrix i (i+1)

/-- Two tied interaction entries that give the exact Cayley action. -/
def FourPortAxis.weights {G K : Type} [Field K] (axis : FourPortAxis)
    (parameter : G → K) (p : G × Bool) : K :=
  let t := parameter p.1
  let a := (1+t^2)/(1-t^2)
  let b := 2*t/(1-t^2)
  match axis with
  | .phase _ => if p.2 then a else b
  | .pair _ => if p.2 then a+b else a-b

end SymPlGH.SheetSelector

namespace SymPlGH.OrderedGraphDisk

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted (tiedBinaryWeight)
open SymPlGH.SheetSelector SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K G : Type} [Field K] [NeZero (2 : K)] {d : ℕ}
variable {conjugate : K →+* K} {tables : Set (Matrix (Cube d) (Cube d) K)}

end SymPlGH.OrderedGraphDisk
