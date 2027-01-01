module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Gradings spanned by a basis

Let `b` be a basis of an `R`-algebra `A` indexed by `K`, and let `δ : K → ι` assign a degree to each
basis vector. The submodules `basisGrading b δ d`, spanned by the basis vectors of degree `d`, form an
internal direct sum decomposition of `A`. If `1` has degree `0` and the product of two basis vectors
lies in the span of the basis vectors of the sum of their degrees, these submodules form a graded
algebra.

This is the grading of the free graded-commutative algebra by the multidegree of the classes in
Lemma 15.24: there the ordered monomials form a basis, and the product
of two ordered monomials is `0` or `±` an ordered monomial of the sum of the multidegrees.

## Main declarations

* `SymPlGH.Algebra.SuperPoly.basisGrading b δ d`: the span of the basis vectors of degree `d`.
* `SymPlGH.Algebra.SuperPoly.isInternal_basisGrading`: these spans form an internal direct sum.
* `SymPlGH.Algebra.SuperPoly.basisGradedAlgebra`: the graded algebra structure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

open scoped Pointwise

variable {R A K ι : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Module.Basis K R A)
  (δ : K → ι)

/-- The span of the basis vectors of degree `d`. -/
def basisGrading (d : ι) : Submodule R A :=
  Submodule.span R (b '' {k | δ k = d})

/-- Each basis vector lies in the graded piece of its own degree. -/
theorem basis_mem_basisGrading (k : K) : b k ∈ basisGrading b δ (δ k) :=
  Submodule.subset_span ⟨k, rfl, rfl⟩

/-- The spans of the basis vectors of each degree form an internal direct sum. -/
theorem isInternal_basisGrading [DecidableEq ι] : DirectSum.IsInternal (basisGrading b δ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun d => ?_, ?_⟩
  · refine (b.linearIndependent.disjoint_span_image
      (s := {k | δ k = d}) (t := {k | δ k ≠ d}) ?_).mono_right ?_
    · exact Set.disjoint_left.2 fun k h1 h2 => h2 h1
    · refine iSup₂_le fun d' hd' => Submodule.span_mono ?_
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, fun h => hd' (hk.symm.trans h), rfl⟩
  · refine eq_top_iff.2 ?_
    rw [← b.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (δ k) (basis_mem_basisGrading b δ k)

/-- If the basis elements multiply compatibly with the degree, then the product of elements of
    degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_basisGrading [Add ι]
    (mul_mem : ∀ k l, b k * b l ∈ basisGrading b δ (δ k + δ l)) {i j : ι} {x y : A}
    (hx : x ∈ basisGrading b δ i) (hy : y ∈ basisGrading b δ j) :
    x * y ∈ basisGrading b δ (i + j) := by
  have hxy := Submodule.mul_mem_mul hx hy
  rw [basisGrading, basisGrading, Submodule.span_mul_span] at hxy
  refine Submodule.span_le.2 ?_ hxy
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  simp only [Set.mem_ofPred_eq] at hk hl
  subst hk hl
  exact mul_mem k l

/-- **The graded algebra structure spanned by a basis**: if `1` has degree `0` and products of basis
vectors are homogeneous of the sum of the degrees, the spans of the basis vectors of each degree form a
graded algebra. -/
@[instance_reducible]
def basisGradedAlgebra [DecidableEq ι] [AddMonoid ι]
    (one_mem : (1 : A) ∈ basisGrading b δ 0)
    (mul_mem : ∀ k l, b k * b l ∈ basisGrading b δ (δ k + δ l)) :
    GradedAlgebra (basisGrading b δ) :=
  { (isInternal_basisGrading b δ).chooseDecomposition with
    one_mem := one_mem
    mul_mem := fun _ _ _ _ hx hy => mul_mem_basisGrading b δ mul_mem hx hy }

end SymPlGH.Algebra.SuperPoly
