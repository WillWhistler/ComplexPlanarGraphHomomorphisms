module

public import SymPlGH.Diagram.OrderedGadgetStrand
public import SymPlGH.Diagram.OrderedGadgetRotation
public import SymPlGH.Diagram.OrderedGadgetJuxtapositionPlanarity
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairPlanarity
public import SymPlGH.Source.PairGlueTwoCycleGenus
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun

/-!
# Matrix values of ordered binary gadgets

Two ordered boundary ports determine a matrix: the first is its row and the
second its column. The identity strand is the identity matrix. Gluing the
following port of one gadget to the initial port of another gives matrix
multiplication, with the remaining boundary order fixed as row then column.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The matrix read from the two ordered ports of an open gadget. -/
def binaryMatrix [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    Matrix (Domain domainCardinality) (Domain domainCardinality) R :=
  fun row column => gadget.evaluate ![row, column]

/-- The binary matrix of a two-port gadget at `(row, column)` is its value at that pair of boundary
    states. -/
@[simp]
theorem binaryMatrix_apply [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2)
    (row column : Domain domainCardinality) :
    gadget.binaryMatrix row column =
      gadget.evaluate ![row, column] := rfl

/-- Series composition glues the following port of the first gadget to the
initial port of the second. The other two ports remain in that order. -/
def series
    (first second : OrderedGadget R domainCardinality 2) :
    OrderedGadget R domainCardinality 2 :=
  (first.juxtapose second).closePair (1 : Fin 4) (2 : Fin 4)
    (by decide)

/-- Closing the two ports of a componentwise outer-plane binary gadget
preserves componentwise planarity. The boundary vertex is exactly the
two-dart cycle suppressed by the source theorem. -/
theorem closePair_binary_isComponentwiseOuterPlane
    (gadget : OrderedGadget R domainCardinality 2)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.closePair 0 1 (by decide)).IsComponentwiseOuterPlane := by
  have hfirst :
      gadget.codePort (0 : Fin 2) =
        Fin.cast gadget.boundaryCount_eq.symm 0 := by
    apply Fin.ext
    have hval := gadget.boundaryEquiv_val (gadget.codePort (0 : Fin 2))
    have hinv : gadget.boundaryEquiv (gadget.codePort 0) = 0 :=
      gadget.boundaryEquiv.apply_symm_apply 0
    rw [hinv] at hval
    simpa using hval.symm
  have hsecond :
      gadget.codePort (1 : Fin 2) =
        Fin.cast gadget.boundaryCount_eq.symm 1 := by
    apply Fin.ext
    have hval := gadget.boundaryEquiv_val (gadget.codePort (1 : Fin 2))
    have hinv : gadget.boundaryEquiv (gadget.codePort 1) = 1 :=
      gadget.boundaryEquiv.apply_symm_apply 1
    rw [hinv] at hval
    simpa using hval.symm
  have hcycle :=
    Source.ShapeCode.boundaryTwo_isDisplayedTwoCycle
      gadget.shape gadget.wellFormed gadget.boundaryCount_eq
  rw [← hfirst, ← hsecond] at hcycle
  exact Source.ShapeCode.gluePair_isPlanar_of_twoCycle
    gadget.shape gadget.wellFormed
    (gadget.codePort 0) (gadget.codePort 1)
    (gadget.codePort_ne (by decide)) hcycle hplanar

end SymPlGH.Diagram.OrderedGadget
