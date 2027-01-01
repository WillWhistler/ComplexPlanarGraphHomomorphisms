module

public import SymPlGH.Problem.Four.FourPortPinSeparation
public import SymPlGH.Problem.Tied.TiedFourPortFourierDeterminants
public import SymPlGH.Problem.Four.FourPortSpinRotation
public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Tied.TiedGridProductMaps
public import SymPlGH.Problem.WeightedVertexStar
public import SymPlGH.Problem.Tied.TiedPortWalshAction
public import SymPlGH.Core.SignedPermutationMatrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import SymPlGH.Problem.CliffordPairActions
/-!
# Placed phase edges on a ternary disk

A rotation places the selected port last for edge attachment and
then restores the cut. The tied table is specified by the two
Walsh eigenvalues of each group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted (tiedBinaryWeight)
open SymPlGH.SheetSelector SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {G K : Type} [Field K] {d : ℕ}
variable {conjugate : K →+* K} {tables : Set (Matrix (Cube d) (Cube d) K)}

/-- Recover equal and unequal physical weights from two Walsh
eigenvalues. -/
def tiedPhaseWeights (eigen : G → Bool → K) (p : G × Bool) : K :=
  if p.2 then (eigen p.1 false + eigen p.1 true) / 2
  else (eigen p.1 false - eigen p.1 true) / 2

/-- The tied phase weights recombine with the bit sign to the eigenvalue. -/
theorem tiedPhaseWeights_read [NeZero (2 : K)] (eigen : G → Bool → K) (g : G) (b : Bool) :
    tiedPhaseWeights eigen (g,true) + bitSign b * tiedPhaseWeights eigen (g,false) = eigen g b := by
  cases b <;> simp only [tiedPhaseWeights,bitSign,ite_true, Bool.false_eq_true, ite_false, one_mul,
    neg_one_mul] <;> field_simp [NeZero.ne (2 : K)] <;> ring

end SymPlGH.OrderedGraphDisk
