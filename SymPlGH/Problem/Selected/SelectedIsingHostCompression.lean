module

public import PlanarHom.BooleanMatrix
public import SymPlGH.Core.Boolean.BooleanGroupQuadraticPhase
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Ring
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure
public import SymPlGH.Problem.OneRootHostRecord
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Set.Card
public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
/-!
# Host compression on a selected Ising block

The host inclusion stays in one original parent block and takes
the normalized constant vector on its actual hidden fibre.
The return intertwines this inclusion and the compressed Ising
matrix, with the recorded scale and hidden width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped Classical BigOperators Matrix Kronecker

set_option backward.isDefEq.respectTransparency false

variable {B H : Type} [Fintype B] [Fintype H] [Nonempty H] {e : ℕ}

local notation "Physical" => ((Cube e × H) × B)

end SymPlGH.TwoSorted
