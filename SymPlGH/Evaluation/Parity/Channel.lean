module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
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
# Unital mixtures of unitary conjugations

The Hilbert–Schmidt calculus behind Section 16. For a family `K a` of `q`
unitary matrices, `avg K X = q⁻¹ ∑ₐ Kₐ X Kₐᴴ`.

* `ip A B = tr (Aᴴ B)` with `ip A A = ‖A‖²` (`nsq`);
* `ip_avg`: the adjoint of `avg K` is `avg Kᴴ`;
* `variance`: `∑ₐ ‖Kₐ X Kₐᴴ - avg K X‖² = q (‖X‖² - ‖avg K X‖²)`, so
  `avg K` is a contraction, with equality exactly when all conjugates
  agree (strict convexity of the norm).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity.Channel

open scoped Matrix BigOperators ComplexConjugate

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The Hilbert–Schmidt pairing `tr (Aᴴ B)`. -/
def ip (A B : Mat) : ℂ := (Aᴴ * B).trace

/-- The squared Hilbert–Schmidt norm. -/
def nsq (A : Mat) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

/-- The Hilbert–Schmidt inner product, entrywise. -/
theorem ip_apply (A B : Mat) : ip A B = ∑ i, ∑ j, star (A j i) * B j i := by
  simp [ip, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The inner product is additive in its left argument. -/
theorem ip_add_left (A A' B : Mat) : ip (A + A') B = ip A B + ip A' B := by
  simp [ip, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

/-- The inner product is additive in its right argument. -/
theorem ip_add_right (A B B' : Mat) : ip A (B + B') = ip A B + ip A B' := by
  simp [ip, Matrix.mul_add, Matrix.trace_add]

/-- The inner product is additive over differences in its left argument. -/
theorem ip_sub_left (A A' B : Mat) : ip (A - A') B = ip A B - ip A' B := by
  simp [ip, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-- The inner product is additive over differences in its right argument. -/
theorem ip_sub_right (A B B' : Mat) : ip A (B - B') = ip A B - ip A B' := by
  simp [ip, Matrix.mul_sub, Matrix.trace_sub]

/-- The inner product is conjugate-linear in its left argument. -/
theorem ip_smul_left (c : ℂ) (A B : Mat) : ip (c • A) B = star c * ip A B := by
  simp [ip, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- The inner product is linear in its right argument. -/
theorem ip_smul_right (c : ℂ) (A B : Mat) : ip A (c • B) = c * ip A B := by
  simp [ip, Matrix.mul_smul, Matrix.trace_smul]

/-- The inner product is additive over finite sums in its left argument. -/
theorem ip_sum_left {ι : Type*} (s : Finset ι) (A : ι → Mat) (B : Mat) :
    ip (∑ i ∈ s, A i) B = ∑ i ∈ s, ip (A i) B := by
  simp [ip, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]

/-- The inner product is additive over finite sums in its right argument. -/
theorem ip_sum_right {ι : Type*} (s : Finset ι) (A : Mat) (B : ι → Mat) :
    ip A (∑ i ∈ s, B i) = ∑ i ∈ s, ip A (B i) := by
  simp [ip, Finset.mul_sum, Matrix.trace_sum]

/-- The inner product with zero on the left is zero. -/
theorem ip_zero_left (B : Mat) : ip 0 B = 0 := by simp [ip]

/-- Swapping the arguments of the inner product conjugates it. -/
theorem ip_conj (A B : Mat) : ip B A = star (ip A B) := by
  rw [ip_apply, ip_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, star_star, mul_comm]

/-- The inner product of a matrix with itself is its squared norm. -/
theorem ip_self (A : Mat) : ip A A = (nsq A : ℂ) := by
  rw [ip_apply, nsq, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- Squared norms are nonnegative. -/
theorem nsq_nonneg (A : Mat) : 0 ≤ nsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The squared norm vanishes iff the matrix does. -/
theorem nsq_eq_zero_iff (A : Mat) : nsq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)).mp h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Complex.normSq_nonneg (A i j)).mp h1 j (Finset.mem_univ _)
    simpa using h2
  · rintro rfl
    simp [nsq]

/-- A matrix with zero inner product with itself is zero. -/
theorem eq_zero_of_ip_self (A : Mat) (h : ip A A = 0) : A = 0 := by
  rw [ip_self] at h
  exact (nsq_eq_zero_iff A).mp (by exact_mod_cast h)

/-- Moving a left factor across the pairing. -/
theorem ip_mul_left (M A B : Mat) : ip (M * A) B = ip A (Mᴴ * B) := by
  simp [ip, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Moving a right factor across the pairing. -/
theorem ip_mul_right (A M B : Mat) : ip (A * M) B = ip A (B * Mᴴ) := by
  unfold ip
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- The unital average of conjugations by a family `K` of matrices. -/
def avg (K : Fin n → Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := (n : ℂ)⁻¹ • ∑ a, K a * X * (K a)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply, smul_comm c]

/-- The average of the conjugations by `n` matrices `K a` is `(1 / n) • ∑ a, K a * X * (K a)ᴴ`. -/
theorem avg_apply (K : Fin n → Mat) (X : Mat) :
    avg K X = (n : ℂ)⁻¹ • ∑ a, K a * X * (K a)ᴴ := rfl

/-- The adjoint family. -/
def adjFam (K : Fin n → Mat) : Fin n → Mat := fun a => (K a)ᴴ

/-- **The adjoint of a mixture of conjugations** is the mixture of the
adjoint conjugations. -/
theorem ip_avg (K : Fin n → Mat) (X Y : Mat) : ip (avg K X) Y = ip X (avg (adjFam K) Y) := by
  rw [avg_apply, avg_apply, ip_smul_left, ip_smul_right, ip_sum_left, ip_sum_right]
  have hr : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [hr]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ip_mul_right, ip_mul_left]
  simp [adjFam, Matrix.mul_assoc]

/-- Unitary conjugation preserves the pairing. -/
theorem ip_conjugate {K : Mat} (hK : Kᴴ * K = 1) (X Y : Mat) :
    ip (K * X * Kᴴ) (K * Y * Kᴴ) = ip X Y := by
  rw [ip_mul_right, ip_mul_left, Matrix.conjTranspose_conjTranspose]
  have : Kᴴ * (K * Y * Kᴴ * K) = Y := by
    rw [show Kᴴ * (K * Y * Kᴴ * K) = (Kᴴ * K) * Y * (Kᴴ * K) by simp only [Matrix.mul_assoc],
      hK, Matrix.one_mul, Matrix.mul_one]
  rw [this]

/-- **The variance identity**: the mean squared distance of the
conjugates from their average is the drop of the squared norm. -/
theorem variance (K : Fin n → Mat) (hK : ∀ a, (K a)ᴴ * K a = 1) (hn : 0 < n) (X : Mat) :
    ∑ a, ip (K a * X * (K a)ᴴ - avg K X) (K a * X * (K a)ᴴ - avg K X) =
      (n : ℂ) * (ip X X - ip (avg K X) (avg K X)) := by
  set M := avg K X with hM
  have hsum : ∑ a, K a * X * (K a)ᴴ = (n : ℂ) • M := by
    rw [hM, avg_apply, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have expand : ∀ a, ip (K a * X * (K a)ᴴ - M) (K a * X * (K a)ᴴ - M) =
      ip X X - ip (K a * X * (K a)ᴴ) M - ip M (K a * X * (K a)ᴴ) + ip M M := by
    intro a
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_conjugate (hK a)]
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ip_sum_left, ← ip_sum_right, hsum, ip_smul_left, ip_smul_right]
  have : star (n : ℂ) = n := by simp
  rw [this]
  ring

/-- **Contraction**: `‖avg K X‖² ≤ ‖X‖²`. -/
theorem nsq_avg_le (K : Fin n → Mat) (hK : ∀ a, (K a)ᴴ * K a = 1) (hn : 0 < n) (X : Mat) :
    nsq (avg K X) ≤ nsq X := by
  have h := variance K hK hn X
  simp only [ip_self] at h
  have hre : ((∑ a, nsq (K a * X * (K a)ᴴ - avg K X) : ℝ) : ℂ) =
      ((n * (nsq X - nsq (avg K X)) : ℝ) : ℂ) := by
    push_cast
    exact h
  have hre' := Complex.ofReal_injective hre
  have hpos : 0 ≤ ∑ a, nsq (K a * X * (K a)ᴴ - avg K X) := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  rw [hre'] at hpos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- **Equality case**: if the average keeps the norm, every conjugate is
the average. -/
theorem conj_eq_avg_of_nsq_eq (K : Fin n → Mat) (hK : ∀ a, (K a)ᴴ * K a = 1) (hn : 0 < n)
    (X : Mat) (h : nsq (avg K X) = nsq X) (a : Fin n) : K a * X * (K a)ᴴ = avg K X := by
  have hv := variance K hK hn X
  simp only [ip_self, h, sub_self, mul_zero] at hv
  have hre : (∑ b, nsq (K b * X * (K b)ᴴ - avg K X) : ℝ) = 0 := by exact_mod_cast hv
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => nsq_nonneg _).mp hre a
    (Finset.mem_univ a)
  exact sub_eq_zero.mp ((nsq_eq_zero_iff _).mp hz)

end SymPlGH.Evaluation.Parity.Channel
