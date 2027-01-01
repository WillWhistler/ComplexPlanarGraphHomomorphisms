module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Basis.Defs
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Invertible coordinate changes on homogeneous polynomials

This is the remaining algebraic step of Xia–Zhang–Zhao (2007),
Theorem 4: an invertible three-coordinate linear change induces an
invertible map on homogeneous polynomials of every degree. The
coefficient matrix of that map is the `T` factor in the paper's
interpolation matrix.
-/

@[expose] public section

namespace SymPlGH.XZZ

open scoped BigOperators Matrix
open Module

variable {K : Type*} [Field K]

/-- Degree-`n` monomial exponents in three variables. -/
abbrev DegreeThreeMonomial (n : ℕ) :=
  {d : Fin 3 →₀ ℕ // d.degree = n}

/-- There are finitely many monomials of a given degree in three variables. -/
instance degreeThreeMonomialFinite (n : ℕ) :
    Finite (DegreeThreeMonomial n) :=
  (Finsupp.finite_of_degree_eq (σ := Fin 3) n).to_subtype

/-- There are finitely many monomials of a given degree in three variables. -/
noncomputable instance degreeThreeMonomialFintype (n : ℕ) :
    Fintype (DegreeThreeMonomial n) := Fintype.ofFinite _

/-- The linear form sent to the `i`th variable by a coordinate
matrix. -/
noncomputable def coordinateLinearForm (A : Matrix (Fin 3) (Fin 3) K)
    (i : Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- The polynomial substitution induced by a three-coordinate
linear map. -/
noncomputable def coordinateSubstitution (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (coordinateLinearForm A)

/-- The coordinate linear forms are homogeneous of degree one. -/
theorem coordinateLinearForm_homogeneous
    (A : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) :
    (coordinateLinearForm A i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- Linear substitution preserves each homogeneous degree. -/
theorem coordinateSubstitution_homogeneous
    (A : Matrix (Fin 3) (Fin 3) K)
    {n : ℕ} {p : MvPolynomial (Fin 3) K}
    (hp : p.IsHomogeneous n) :
    (coordinateSubstitution A p).IsHomogeneous n := by
  simpa only [coordinateSubstitution, one_mul] using
    hp.aeval (coordinateLinearForm A)
      (coordinateLinearForm_homogeneous A)

/-- Evaluating the substituted coordinate is ordinary matrix-vector
multiplication. -/
theorem eval_coordinateLinearForm
    (A : Matrix (Fin 3) (Fin 3) K)
    (vector : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval vector (coordinateLinearForm A i) =
      A.mulVec vector i := by
  classical
  simp [coordinateLinearForm, Matrix.mulVec,
    dotProduct, mul_comm]

/-- Evaluation commutes with coordinate substitution. -/
theorem eval_coordinateSubstitution
    (A : Matrix (Fin 3) (Fin 3) K)
    (vector : Fin 3 → K)
    (p : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval vector (coordinateSubstitution A p) =
      MvPolynomial.eval (A.mulVec vector) p := by
  let lhs : MvPolynomial (Fin 3) K →ₐ[K] K :=
    (MvPolynomial.aeval vector).comp (coordinateSubstitution A)
  let rhs : MvPolynomial (Fin 3) K →ₐ[K] K :=
    MvPolynomial.aeval (A.mulVec vector)
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [lhs, rhs, coordinateSubstitution,
      MvPolynomial.aeval_eq_eval] using
      eval_coordinateLinearForm A vector i
  exact congrArg (fun f : MvPolynomial (Fin 3) K →ₐ[K] K => f p) heq

/-- An invertible coordinate matrix acts injectively on every
homogeneous degree. Surjectivity of its action on coordinate vectors
lets polynomial evaluation detect the kernel. -/
theorem coordinateSubstitution_injective_on_degree
    [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det ≠ 0)
    {n : ℕ} {p q : MvPolynomial (Fin 3) K}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (heq : coordinateSubstitution A p =
      coordinateSubstitution A q) :
    p = q := by
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr hA)
  have hsurj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  have hsub : coordinateSubstitution A (p - q) = 0 := by
    simp [map_sub, heq]
  have hzero : p - q = 0 :=
    (hp.sub hq).eq_zero_of_forall_eval_eq_zero (by
      intro vector
      obtain ⟨preimage, hpreimage⟩ := hsurj vector
      rw [← hpreimage, ← eval_coordinateSubstitution A preimage,
        hsub]
      simp)
  exact sub_eq_zero.mp hzero

/-- The matrix's action restricted to the homogeneous degree-`n`
subspace. -/
noncomputable def homogeneousCoordinateSubstitution
    (A : Matrix (Fin 3) (Fin 3) K) (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K n →ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin 3) K n where
  toFun p := ⟨coordinateSubstitution A p.val,
    coordinateSubstitution_homogeneous A p.property⟩
  map_add' p q := by
    apply Subtype.ext
    simp [coordinateSubstitution]
  map_smul' scalar p := by
    apply Subtype.ext
    simp [coordinateSubstitution]

/-- Xia–Zhang–Zhao Theorem 4's symmetric-power step: every
invertible three-coordinate matrix induces an equivalence on
homogeneous polynomials of each degree. -/
noncomputable def homogeneousCoordinateEquiv
    [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det ≠ 0)
    (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K n ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin 3) K n := by
  haveI : FiniteDimensional K
      (MvPolynomial.homogeneousSubmodule (Fin 3) K n) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (MvPolynomial.homogeneousSubmodule_fg (Fin 3) K n)
  apply LinearEquiv.ofInjectiveEndo
    (homogeneousCoordinateSubstitution A n)
  intro p q heq
  apply Subtype.ext
  exact coordinateSubstitution_injective_on_degree A hA
    p.property q.property (congrArg Subtype.val heq)

/-- The determinant of the induced degree-`n` coefficient change is
nonzero. This statement is independent of the basis used to write
the paper's matrix `T`. -/
theorem homogeneousCoordinateSubstitution_det_ne_zero
    [Infinite K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det ≠ 0)
    (n : ℕ) :
    LinearMap.det (homogeneousCoordinateSubstitution A n) ≠ 0 := by
  haveI : FiniteDimensional K
      (MvPolynomial.homogeneousSubmodule (Fin 3) K n) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (MvPolynomial.homogeneousSubmodule_fg (Fin 3) K n)
  have heq :
      (homogeneousCoordinateEquiv A hA n :
          MvPolynomial.homogeneousSubmodule (Fin 3) K n →ₗ[K]
            MvPolynomial.homogeneousSubmodule (Fin 3) K n) =
        homogeneousCoordinateSubstitution A n := rfl
  rw [← heq, ← LinearEquiv.coe_det]
  exact Units.ne_zero _

end SymPlGH.XZZ
