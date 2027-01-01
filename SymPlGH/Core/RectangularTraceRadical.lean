module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Rectangular trace-negligible matrix spaces

For two spaces of oppositely oriented rectangular matrices, an operator is
negligible if its matrix-trace closure against every operator in the
opposite space vanishes. The negligible operators form a linear subspace.
Left and right composition preserve negligibility whenever the available
matrix spaces are closed under the corresponding compositions.
-/

@[expose] public section

namespace SymPlGH

variable {F : Type*} [Field F]
variable {α β γ δ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The left annihilator of the rectangular matrix-trace pairing between
two chosen, oppositely oriented matrix spaces. -/
def matrixTraceLeftRadical
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) : Submodule F U where
  carrier := {x | ∀ y : V, Matrix.trace (x.1 * y.1) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z
    change Matrix.trace ((x.1 + y.1) * z.1) = 0
    rw [Matrix.add_mul, Matrix.trace_add]
    simpa using congrArg₂ (· + ·) (hx z) (hy z)
  smul_mem' := by
    intro c x hx y
    simpa [Matrix.smul_mul, Matrix.trace_smul] using
      congrArg (c • ·) (hx y)

/-- An element lies in the left trace radical exactly when its trace pairing with every element of
    `V` vanishes. -/
@[simp]
theorem mem_matrixTraceLeftRadical_iff
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) (x : U) :
    x ∈ matrixTraceLeftRadical U V ↔
      ∀ y : V, Matrix.trace (x.1 * y.1) = 0 := Iff.rfl

/-- The right annihilator of the same pairing. Cyclicity identifies it
with the left annihilator after swapping the two spaces. -/
def matrixTraceRightRadical
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) : Submodule F V :=
  matrixTraceLeftRadical V U

/-- An element lies in the right trace radical exactly when its trace pairing with everything
    vanishes. -/
@[simp]
theorem mem_matrixTraceRightRadical_iff
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) (y : V) :
    y ∈ matrixTraceRightRadical U V ↔
      ∀ x : U, Matrix.trace (x.1 * y.1) = 0 := by
  change (∀ x : U, Matrix.trace (y.1 * x.1) = 0) ↔ _
  constructor
  · intro h x
    rw [Matrix.trace_mul_comm]
    exact h x
  · intro h x
    rw [Matrix.trace_mul_comm]
    exact h x

/-- The rectangular matrix-trace pairing, linear in both inputs. -/
def matrixTracePairing
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) : U →ₗ[F] V →ₗ[F] F where
  toFun x :=
    { toFun := fun y => Matrix.trace (x.1 * y.1)
      map_add' := by
        intro y z
        change Matrix.trace (x.1 * (y.1 + z.1)) = _
        rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c y
        change Matrix.trace (x.1 * (c • y.1)) = _
        rw [Matrix.mul_smul, Matrix.trace_smul]
        rfl }
  map_add' := by
    intro x y
    ext z
    change Matrix.trace ((x.1 + y.1) * z.1) = _
    rw [Matrix.add_mul, Matrix.trace_add]
    rfl
  map_smul' := by
    intro c x
    ext z
    change Matrix.trace ((c • x.1) * z.1) = _
    rw [Matrix.smul_mul, Matrix.trace_smul]
    rfl

/-- The trace pairing is the trace of the product. -/
@[simp]
theorem matrixTracePairing_apply
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) (x : U) (y : V) :
    matrixTracePairing U V x y = Matrix.trace (x.1 * y.1) := rfl

/-- The matrix-trace pairing descends to the quotients by its left and
right radicals. -/
def visibleRectangularTracePairing
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) :
    (U ⧸ matrixTraceLeftRadical U V) →ₗ[F]
      (V ⧸ matrixTraceRightRadical U V) →ₗ[F] F :=
  (matrixTracePairing U V).liftQ₂
    (matrixTraceLeftRadical U V) (matrixTraceRightRadical U V)
    (by
      intro x hx
      ext y
      exact hx y)
    (by
      intro y hy
      ext x
      exact (mem_matrixTraceRightRadical_iff U V y).mp hy x)

/-- The visible trace pairing on classes is the trace of the product. -/
@[simp]
theorem visibleRectangularTracePairing_mk
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F)) (x : U) (y : V) :
    visibleRectangularTracePairing U V
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Matrix.trace (x.1 * y.1) := rfl

/-- Negligibility is stable under composition on the left, provided
the opposite space is closed under the matching composition on the right. -/
theorem matrixTraceLeftRadical_mul_left
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F))
    (U' : Submodule F (Matrix γ β F))
    (V' : Submodule F (Matrix β γ F))
    (A : Matrix γ α F)
    (hAU : ∀ x ∈ U, A * x ∈ U')
    (hVA : ∀ y ∈ V', y * A ∈ V)
    (x : U) (hx : x ∈ matrixTraceLeftRadical U V) :
    (⟨A * x.1, hAU x.1 x.2⟩ : U') ∈
      matrixTraceLeftRadical U' V' := by
  intro y
  have h := hx ⟨y.1 * A, hVA y.1 y.2⟩
  calc
    Matrix.trace ((A * x.1) * y.1) =
        Matrix.trace (A * (x.1 * y.1)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((x.1 * y.1) * A) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (x.1 * (y.1 * A)) := by rw [Matrix.mul_assoc]
    _ = 0 := h

/-- Negligibility is stable under composition on the right, provided
the opposite space is closed under the matching composition on the left. -/
theorem matrixTraceLeftRadical_mul_right
    (U : Submodule F (Matrix α β F))
    (V : Submodule F (Matrix β α F))
    (U' : Submodule F (Matrix α δ F))
    (V' : Submodule F (Matrix δ α F))
    (B : Matrix β δ F)
    (hUB : ∀ x ∈ U, x * B ∈ U')
    (hBV : ∀ y ∈ V', B * y ∈ V)
    (x : U) (hx : x ∈ matrixTraceLeftRadical U V) :
    (⟨x.1 * B, hUB x.1 x.2⟩ : U') ∈
      matrixTraceLeftRadical U' V' := by
  intro y
  have h := hx ⟨B * y.1, hBV y.1 y.2⟩
  calc
    Matrix.trace ((x.1 * B) * y.1) =
        Matrix.trace (x.1 * (B * y.1)) := by rw [Matrix.mul_assoc]
    _ = 0 := h

end SymPlGH
