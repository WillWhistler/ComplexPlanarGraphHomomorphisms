module

public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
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
public import SymPlGH.Problem.ExposedTernaryAdjacentDressing
public import SymPlGH.Problem.Ordered.OrderedBalancedTemplate

/-!
# A zero pin and a fresh first vertex in the same graph

Add one character edge between slots zero and one. The old
first vertex then becomes private, and the remaining ports
are kept in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval
open scoped Classical

variable {n : ℕ} {V E : Type}

/-- Keep the surviving port numbers and move the first vertex inside. -/
def hideFirstPortIndex : Fin (n+2) ⊕ V ≃ Fin (n+1) ⊕ (Unit ⊕ V) where
  toFun := Sum.elim (Fin.cases (.inr (.inl ())) Sum.inl) (fun v => .inr (.inr v))
  invFun := Sum.elim (fun i => .inl i.succ) (Sum.elim (fun _ => .inl 0) Sum.inr)
  left_inv := by
    rintro (i | v)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  right_inv := by rintro (i | (_ | v)) <;> rfl

/-- Reindex a graph by its surviving ports after closing the first one. -/
def hideFirstPortGraph (G : MultiGraph (Fin (n+2) ⊕ V) E) :
    MultiGraph (Fin (n+1) ⊕ (Unit ⊕ V)) E :=
  G.reindex hideFirstPortIndex (Equiv.refl E)

/-- Raise the first vertex into the interior while fixing the surviving ports. -/
def OrderedBoundaryDrawing.hideFirstPort {G : MultiGraph (Fin (n+2) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : OrderedBoundaryDrawing (hideFirstPortGraph G) := by
  let draw := D.drawing.transport (G.reindexEquiv hideFirstPortIndex (Equiv.refl E))
  apply OrderedBoundaryDrawing.ofNonnegative draw
  · rintro (i | (_ | v))
    · change 0 ≤ (D.drawing.point (.inl i.succ)).2
      rw [D.boundaryAxis]
    · change 0 ≤ (D.drawing.point (.inl 0)).2
      rw [D.boundaryAxis]
    · exact (D.privateVertices v).le
  · exact D.privateCurves
  · exact fun i => D.boundaryAxis i.succ
  · exact fun _ _ lt => D.boundaryOrder (Fin.succ_lt_succ_iff.mpr lt)

variable {C K : Type} [Fintype C] [Field K]

namespace OrderedBalancedTemplate

open PlanarHom.FixedGadgetNetwork PlanarHom.Fisher
open scoped BigOperators Matrix

variable {b : ℕ} {charge : Fin b → ℤ}

end OrderedBalancedTemplate

end SymPlGH

namespace SymPlGH.MixedTriangles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes
open scoped Classical Matrix

variable {K : Type} [Field K] {d : ℕ}

end SymPlGH.MixedTriangles
