module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# Positive tests on Gram matrices

Lemmas 12.7 and 12.8 and Theorem 15.22 (the refinement
test: the traces and the Gram entries are nonnegative code tensors, so on the nonzero
columns there is one squared norm and inner products are either zero or that norm).

A positive matrix is written as a Gram matrix `Xᴴ * X`. For two such matrices the trace of
the product is a squared Frobenius norm; it vanishes exactly when the product vanishes, and
equality of the three traces `τ(AB) = τ(AA) = τ(BB)` forces `A = B`. Together with the
one-value hypothesis of Lemma 15.21 (all nonzero values of the kernel `τ(M_z M_w)` are one number)
this gives the positive test: two nonzero members are equal or have product zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open scoped ComplexOrder

variable {n : Type}

/-- A positive matrix in Gram form `Xᴴ X` (Lemmas 12.7 and 12.8: `M_z ≥ 0`). -/
def IsGram (M : Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (X : Matrix (Fin k) n ℂ), M = Xᴴ * X

/-- Gram matrices are Hermitian. -/
theorem IsGram.isHermitian {M : Matrix n n ℂ} (h : IsGram M) : M.IsHermitian := by
  obtain ⟨k, X, rfl⟩ := h
  exact isHermitian_conjTranspose_mul_self X

/-- Rank-one maps `v v*` are Gram matrices. -/
theorem isGram_vecMulVec (v : n → ℂ) : IsGram (vecMulVec v (star v)) := by
  refine ⟨1, Matrix.of fun _ j => star (v j), ?_⟩
  ext a b
  simp [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply]

/-- Sums of Gram matrices are Gram matrices. -/
theorem IsGram.add {A B : Matrix n n ℂ} (hA : IsGram A) (hB : IsGram B) : IsGram (A + B) := by
  obtain ⟨k, X, rfl⟩ := hA
  obtain ⟨l, Y, rfl⟩ := hB
  refine ⟨k + l, Matrix.of fun i j => Fin.addCases (fun a => X a j) (fun b => Y b j) i, ?_⟩
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Zero is a Gram matrix. -/
theorem IsGram.zero : IsGram (0 : Matrix n n ℂ) := ⟨0, 0, by simp⟩

/-- Nonnegative multiples of Gram matrices are Gram matrices. -/
theorem IsGram.smul {A : Matrix n n ℂ} (hA : IsGram A) {r : ℝ} (hr : 0 ≤ r) :
    IsGram ((r : ℂ) • A) := by
  obtain ⟨k, X, rfl⟩ := hA
  refine ⟨k, ((Real.sqrt r : ℝ) : ℂ) • X, ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr]

/-- The trace of a product of two Gram matrices is a squared Frobenius norm. -/
theorem trace_gram_mul_gram [Fintype n] {k l : ℕ} (X : Matrix (Fin k) n ℂ) (Y : Matrix (Fin l) n ℂ) :
    (Xᴴ * X * (Yᴴ * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc (Xᴴ * X * (Yᴴ * Y)).trace = (Y * (Xᴴ * X * Yᴴ)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (Y * Xᴴ * (X * Yᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- The trace of `Aᴴ A` is nonnegative. -/
theorem trace_conjTranspose_mul_self_nonneg' {m k : Type} [Fintype m] [Fintype k]
    (A : Matrix m k ℂ) : 0 ≤ (Aᴴ * A).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply]
  exact star_mul_self_nonneg (A j i)

/-- See Section 12: `τ(M_z M_w) ≥ 0` for positive `M_z, M_w`. -/
theorem IsGram.trace_mul_nonneg [Fintype n] {A B : Matrix n n ℂ} (hA : IsGram A) (hB : IsGram B) :
    0 ≤ (A * B).trace := by
  obtain ⟨k, X, rfl⟩ := hA
  obtain ⟨l, Y, rfl⟩ := hB
  rw [trace_gram_mul_gram]
  exact trace_conjTranspose_mul_self_nonneg' _

/-- Theorem 15.22: the trace of a product of positive matrices is the squared
Hilbert–Schmidt norm of the product of their square roots, so it vanishes exactly when
the product vanishes (orthogonal supports). -/
theorem IsGram.trace_mul_eq_zero_iff [Fintype n] {A B : Matrix n n ℂ} (hA : IsGram A) (hB : IsGram B) :
    (A * B).trace = 0 ↔ A * B = 0 := by
  obtain ⟨k, X, rfl⟩ := hA
  obtain ⟨l, Y, rfl⟩ := hB
  rw [trace_gram_mul_gram, trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    calc Xᴴ * X * (Yᴴ * Y) = Xᴴ * (X * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    have h2 : (X * Yᴴ)ᴴ * (X * Yᴴ) * ((X * Yᴴ)ᴴ * (X * Yᴴ)) = 0 := by
      have : (X * Yᴴ)ᴴ * (X * Yᴴ) * ((X * Yᴴ)ᴴ * (X * Yᴴ)) =
          Y * (Xᴴ * X * (Yᴴ * Y)) * Xᴴ * X * Yᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [this, h]
      simp
    have h3 : (X * Yᴴ)ᴴ * (X * Yᴴ) = 0 := by
      have := (trace_conjTranspose_mul_self_eq_zero_iff (A := (X * Yᴴ)ᴴ * (X * Yᴴ))).mp
      apply this
      rw [conjTranspose_mul, conjTranspose_conjTranspose, h2, Matrix.trace_zero]
    exact (trace_conjTranspose_mul_self_eq_zero_iff).mp (by rw [h3, Matrix.trace_zero])

/-- A Hermitian matrix with `τ(A A) = 0` is zero. -/
theorem hermitian_eq_zero_of_trace_mul_self [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : (A * A).trace = 0) : A = 0 := by
  have : (Aᴴ * A).trace = 0 := by rw [hA.eq]; exact h
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp this

/-- Equality in the Hilbert–Schmidt inequality (Lemmas 12.7 and 12.8: equality in the Hilbert–Schmidt
inequality for this trace gives `K(z,w) ≠ 0 ↔ M_z = M_w`, the norms also agreeing). -/
theorem hermitian_eq_of_trace_mul_eq [Fintype n] {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : (A * B).trace = (A * A).trace)
    (hBB : (B * B).trace = (A * A).trace) : A = B := by
  have hBA : (B * A).trace = (A * A).trace := by rw [Matrix.trace_mul_comm]; exact hAB
  have hD : (A - B).IsHermitian := hA.sub hB
  have : ((A - B) * (A - B)).trace = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hAB, hBA, hBB]
    ring
  exact sub_eq_zero.mp (hermitian_eq_zero_of_trace_mul_self hD this)

/-- A nonzero Gram matrix has `τ(A A) ≠ 0`. -/
theorem IsGram.trace_mul_self_ne_zero [Fintype n] {A : Matrix n n ℂ} (hA : IsGram A) (h : A ≠ 0) :
    (A * A).trace ≠ 0 := fun t => h (hermitian_eq_zero_of_trace_mul_self hA.isHermitian t)

/-- The one-value hypothesis of Lemma 15.21 on a kernel: all its nonzero values are one number
(Lemma 15.21, applied to an actual code tensor). -/
def OneNonzeroValue {Z : Type} (K : Z → Z → ℂ) : Prop :=
  ∃ c : ℂ, ∀ z w, K z w ≠ 0 → K z w = c

/-- **Positive test** (Lemma 12.7). For positive matrices
`M_z` whose trace kernel `τ(M_z M_w)` has one nonzero value (Lemma 15.21), two nonzero
members are equal or have product zero (orthogonal supports). -/
theorem positiveTest [Fintype n] {Z : Type} (M : Z → Matrix n n ℂ) (pos : ∀ z, IsGram (M z))
    (R1 : OneNonzeroValue fun z w => (M z * M w).trace) {z w : Z} (hz : M z ≠ 0)
    (hw : M w ≠ 0) : M z = M w ∨ M z * M w = 0 := by
  obtain ⟨c, hc⟩ := R1
  by_cases h : (M z * M w).trace = 0
  · exact Or.inr (((pos z).trace_mul_eq_zero_iff (pos w)).mp h)
  · left
    have e1 := hc z w h
    have e2 := hc z z ((pos z).trace_mul_self_ne_zero hz)
    have e3 := hc w w ((pos w).trace_mul_self_ne_zero hw)
    exact hermitian_eq_of_trace_mul_eq (pos z).isHermitian (pos w).isHermitian (e1.trans e2.symm)
      (e3.trans e2.symm)

/-- Lemma 12.7: the kernel detects equality: for nonzero members of the family,
`τ(M_z M_w) ≠ 0 ↔ M_z = M_w`. -/
theorem positiveTest_iff [Fintype n] {Z : Type} (M : Z → Matrix n n ℂ) (pos : ∀ z, IsGram (M z))
    (R1 : OneNonzeroValue fun z w => (M z * M w).trace) {z w : Z} (hz : M z ≠ 0)
    (hw : M w ≠ 0) : (M z * M w).trace ≠ 0 ↔ M z = M w := by
  constructor
  · intro h
    rcases positiveTest M pos R1 hz hw with e | e
    · exact e
    · exact absurd (by rw [e, Matrix.trace_zero]) h
  · intro e
    rw [e]
    exact (pos w).trace_mul_self_ne_zero hw

end SymPlGH.Evaluation.Odd.Overlap
