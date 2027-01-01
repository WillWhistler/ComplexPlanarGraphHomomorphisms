module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Basis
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
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A copy of each defining module inside a faithful representation

A nonzero diagonal matrix unit supplies a vector. Multiplying
this vector by the matrix units in its column embeds the
defining representation of that block in the original carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {H : Type*} [Fintype H] [DecidableEq H]
variable {r : ℕ} (d : Fin r → ℕ)

/-- A finite product of full complex matrix algebras. -/
abbrev SplitMatrixProduct {r : ℕ} (d : Fin r → ℕ) :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ

local notation "A" => SplitMatrixProduct d

/-- Insert a vector in one column of one coefficient block. -/
def splitMatrixColumn {K : Type*} [Field K] (i : Fin r) (b : Fin (d i)) :
    (Fin (d i) → K) →ₗ[K] (∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K) where
  toFun x := Pi.single i (Matrix.of fun j k => if k = b then x j else 0)
  map_add' := by
    intro x y
    funext s
    by_cases h : s = i
    · subst s
      simp only [Pi.single_eq_same, Pi.add_apply]
      ext j k
      by_cases hb : k = b <;> simp [hb]
    · simp [Pi.single_eq_of_ne h]
  map_smul' := by
    intro c x
    funext s
    by_cases h : s = i
    · subst s
      simp only [Pi.single_eq_same, Pi.smul_apply, RingHom.id_apply]
      ext j k
      by_cases hb : k = b <;> simp [hb]
    · simp [Pi.single_eq_of_ne h]

/-- Left multiplication on a selected column is the defining
matrix action of that block. -/
theorem splitMatrixColumn_mul {K : Type*} [Field K] (i : Fin r) (b : Fin (d i))
    (M : ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K) (x : Fin (d i) → K) :
    M * splitMatrixColumn d i b x = splitMatrixColumn d i b (M i *ᵥ x) := by
  funext s
  change M s * (Pi.single i (Matrix.of fun j k => if k = b then x j else 0) : ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K) s =
    (Pi.single i (Matrix.of fun j k => if k = b then (M i *ᵥ x) j else 0) : ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K) s
  by_cases h : s = i
  · subst s
    simp only [Pi.single_eq_same]
    ext j k
    by_cases hb : k = b <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hb]
  · simp [Pi.single_eq_of_ne h]

/-- A selected column records its entire defining vector. -/
theorem splitMatrixColumn_injective {K : Type*} [Field K] (i : Fin r) (b : Fin (d i)) :
    Function.Injective (splitMatrixColumn (K := K) d i b) := by
  intro x y equal
  funext j
  have entry := congrArg (fun M : ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K =>
    M i j b) equal
  simpa [splitMatrixColumn] using entry

/-- Every nonzero block of a faithfully represented split
matrix algebra has its defining module in the carrier. -/
theorem faithfulSplitMatrixRepresentation_exists_blockEmbedding
    (represent : A →ₐ[ℂ] Matrix H H ℂ) (faithful : Function.Injective represent)
    (i : Fin r) (b : Fin (d i)) :
    ∃ W : (Fin (d i) → ℂ) →ₗ[ℂ] (H → ℂ), Function.Injective W ∧
      ∀ M : A, ∀ x : Fin (d i) → ℂ, represent M *ᵥ W x = W (M i *ᵥ x) := by
  let eb : Fin (d i) → ℂ := Pi.single b 1
  let pivot := splitMatrixColumn d i b eb
  have nonzero : pivot ≠ 0 := by
    intro z
    have read := congrArg (fun M : A => M i b b) z
    change ((Pi.single i (Matrix.of fun j k => if k = b then eb j else 0) : A) i) b b = (0 : ℂ) at read
    simp [eb] at read
  have repNonzero : represent pivot ≠ 0 := by
    intro z
    apply nonzero
    apply faithful
    simpa using z
  have vectorPoint : ∃ v : H → ℂ, represent pivot *ᵥ v ≠ 0 := by
    by_contra no
    push Not at no
    apply repNonzero
    ext x y
    simpa using congrFun (no (Pi.single y 1)) x
  obtain ⟨v, hv⟩ := vectorPoint
  let W : (Fin (d i) → ℂ) →ₗ[ℂ] (H → ℂ) := {
    toFun x := represent (splitMatrixColumn d i b x) *ᵥ v
    map_add' x y := by rw [map_add, map_add, Matrix.add_mulVec]
    map_smul' c x := by simp only [map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  have action (M : A) (x : Fin (d i) → ℂ) : represent M *ᵥ W x = W (M i *ᵥ x) := by
    change represent M *ᵥ (represent (splitMatrixColumn d i b x) *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, ← map_mul, splitMatrixColumn_mul]
    rfl
  refine ⟨W, (LinearMap.ker_eq_bot.mp ?_), action⟩
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  funext j
  let test : A := Pi.single i (Matrix.single b j 1)
  have testRead : test i *ᵥ x = x j • eb := by
    change (Pi.single i (Matrix.single b j 1) : A) i *ᵥ x = _
    rw [Pi.single_eq_same, Matrix.single_mulVec_eq, one_mul]
  have read := action test x
  rw [hx, Matrix.mulVec_zero, testRead, map_smul] at read
  have nonzeroW : W eb ≠ 0 := hv
  have result := smul_eq_zero.mp read.symm
  exact result.resolve_right nonzeroW

end SymPlGH.CopyPartition
