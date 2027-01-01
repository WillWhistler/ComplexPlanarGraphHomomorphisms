module

public import SymPlGH.Core.Matrix.MatrixDetLocalizedRegularGenerators
public import Mathlib.RingTheory.FiniteType
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Affine presentation of the rational-point coordinate algebra

The determinant-localized function algebra is reduced and of finite
type over `K`. Every matrix-group point gives an evaluation
`K`-algebra homomorphism, and these evaluations are injective in the
point. This embeds the point-set group into the `K`-points
of an affine scheme. No assertion is made that every scheme point
comes from the original rational-point subgroup.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K]
  [Fintype X] [DecidableEq X]

/-- There are finitely many regular generators. -/
theorem matrixUnitRegularGenerators_finite
    (G : Subgroup (Matrix X X K)ˣ) :
    (matrixUnitRegularGenerators G).Finite := by
  exact (Set.finite_range
    (matrixUnitCoordinateFunction G)).union
      (Set.finite_singleton _)

/-- The regular coordinate algebra of a matrix group is of finite type. -/
noncomputable instance matrixDetLocalizedRegularAlgebra_finiteType
    (G : Subgroup (Matrix X X K)ˣ) :
    Algebra.FiniteType K (matrixDetLocalizedRegularAlgebra G) := by
  rw [matrixDetLocalizedRegularAlgebra_eq_adjoin]
  exact Algebra.FiniteType.adjoin_of_finite
    (matrixUnitRegularGenerators_finite G)

/-- The regular coordinate algebra of a matrix group is reduced. -/
noncomputable instance matrixDetLocalizedRegularAlgebra_isReduced
    (G : Subgroup (Matrix X X K)ˣ) :
    IsReduced (matrixDetLocalizedRegularAlgebra G) :=
  isReduced_of_injective
    (Subalgebra.val (matrixDetLocalizedRegularAlgebra G))
    Subtype.val_injective

end SymPlGH
