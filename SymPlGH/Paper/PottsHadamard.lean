module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SymPlGH.Statement.Classification
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The Potts matrices that are Hadamard matrices

For `q` colours and a number `y`, the Potts matrix `P_q(y)` of order `q` has `y`
on the diagonal and `1` elsewhere. This file proves Lemma 46.1 of the paper
(Section 46.2): for `q ≥ 2`, `P_q(y)` is a nonzero multiple of a Hadamard matrix
exactly at the five pairs `(2, i)`, `(2, -i)`, `(3, ω)`, `(3, ω²)` and `(4, -1)`,
where `ω` is a primitive cube root of unity.

Two forms are given.
* Over the complex numbers, with Mathlib's `Matrix.IsHadamard` (entries of
  absolute value one, `H Hᴴ = q I`): `pottsMatrix_hadamardMultiple_iff`.
* Over the algebraic numbers, with the paper's notion
  `SymPlGH.Classification.IsHadamard` (entries roots of unity, `H H* = q I`):
  `pottsMatrix_hadamardMultiple_iff_qbar`.

The proof follows the paper: the entries of a multiple of a Hadamard matrix have
one absolute value, so `|y| = 1`; two distinct rows are orthogonal exactly when
`y + ȳ + q - 2 = 0`; so the real part of `y` is `1 - q/2 ≥ -1`, whence `q ≤ 4`, and
`y` is a root of `y² + (q - 2) y + 1`.
-/

@[expose] public section

namespace SymPlGH.Paper.Potts

open Matrix

/-- The Potts matrix `P_q(y)`: the matrix of order `q` with `y` on the diagonal
and `1` elsewhere. -/
def pottsMatrix {K : Type*} [One K] (q : ℕ) (y : K) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun a b => if a = b then y else 1

@[simp] theorem pottsMatrix_apply {K : Type*} [One K] (q : ℕ) (y : K) (a b : Fin q) :
    pottsMatrix q y a b = if a = b then y else 1 := rfl

/-- The five pairs `(q, y)` of the lemma, for a square root `i` of `-1` and a
primitive cube root of unity `ω`: `(2, i)`, `(2, -i)`, `(3, ω)`, `(3, ω²)` and
`(4, -1)`. -/
def PottsHadamardPair {K : Type*} [Ring K] (i ω : K) (q : ℕ) (y : K) : Prop :=
  (q = 2 ∧ y = i) ∨ (q = 2 ∧ y = -i) ∨ (q = 3 ∧ y = ω) ∨ (q = 3 ∧ y = ω ^ 2) ∨
    (q = 4 ∧ y = -1)

section Field

variable {K : Type*} [Field K] {q : ℕ}

/-- The inner product of two distinct rows of a Potts-type pattern: the sum over
`k` of `(u if k = a, else 1)` times `(v if k = b, else 1)` is `q - 2 + u + v`. -/
theorem sum_ite_mul_ite_of_ne {a b : Fin q} (hab : a ≠ b) (u v : K) :
    ∑ k, (if a = k then u else 1) * (if b = k then v else 1) = (q : K) - 2 + u + v := by
  have h : ∀ k : Fin q, (if a = k then u else 1) * (if b = k then v else 1) =
      1 + ((if a = k then u - 1 else 0) + (if b = k then v - 1 else 0)) := by
    intro k
    by_cases ha : a = k <;> by_cases hb : b = k
    · exact absurd (ha.trans hb.symm) hab
    all_goals simp [ha, hb]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The same sum for one row with itself: `q - 1 + u v`. -/
theorem sum_ite_mul_ite_self (a : Fin q) (u v : K) :
    ∑ k, (if a = k then u else 1) * (if a = k then v else 1) = (q : K) - 1 + u * v := by
  have h : ∀ k : Fin q, (if a = k then u else 1) * (if a = k then v else 1) =
      1 + (if a = k then u * v - 1 else 0) := by
    intro k
    by_cases ha : a = k <;> simp [ha]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- If `y v = 1`, then `q - 2 + y + v = 0` exactly when `y² + (q - 2) y + 1 = 0`. -/
theorem orth_iff_quadratic {y v : K} (hyv : y * v = 1) :
    (q : K) - 2 + y + v = 0 ↔ y ^ 2 + ((q : K) - 2) * y + 1 = 0 := by
  constructor
  · intro h
    linear_combination y * h - hyv
  · intro h
    linear_combination v * h - (y + ((q : K) - 2)) * hyv

/-- The roots of `y² + (q - 2) y + 1` for `2 ≤ q ≤ 4` are the five pairs. -/
theorem quadratic_iff_pottsHadamardPair {i ω : K} (hi : i ^ 2 = -1)
    (hω : ω ^ 2 + ω + 1 = 0) (y : K) :
    ((2 ≤ q ∧ q ≤ 4) ∧ y ^ 2 + ((q : K) - 2) * y + 1 = 0) ↔
      PottsHadamardPair i ω q y := by
  constructor
  · rintro ⟨⟨h2, h4⟩, h⟩
    interval_cases q
    · have h' : (y - i) * (y + i) = 0 := by push_cast at h; linear_combination h - hi
      rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl ⟨rfl, sub_eq_zero.mp h'⟩
      · exact Or.inr (Or.inl ⟨rfl, eq_neg_of_add_eq_zero_left h'⟩)
    · have h' : (y - ω) * (y - ω ^ 2) = 0 := by
        push_cast at h; linear_combination h + (ω - 1 - y) * hω
      rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, sub_eq_zero.mp h'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, sub_eq_zero.mp h'⟩)))
    · have h' : (y + 1) * (y + 1) = 0 := by push_cast at h; linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, eq_neg_of_add_eq_zero_left (mul_self_eq_zero.mp h')⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, by push_cast; linear_combination hi⟩
    · exact ⟨by omega, by push_cast; linear_combination hi⟩
    · exact ⟨by omega, by push_cast; linear_combination hω⟩
    · exact ⟨by omega, by push_cast; linear_combination (ω ^ 2 - ω + 1) * hω⟩
    · exact ⟨by omega, by push_cast; ring⟩

end Field

/-- A primitive cube root of unity `ω` satisfies `ω² + ω + 1 = 0`. -/
theorem sq_add_self_add_one_of_isPrimitiveRoot {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 3) : ω ^ 2 + ω + 1 = 0 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by norm_num))
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h).resolve_left h1

/-! ### Over the complex numbers -/

section Complex

open Complex ComplexConjugate

variable {q : ℕ}

theorem pottsMatrix_mul_conjTranspose_apply (y : ℂ) (a b : Fin q) :
    (pottsMatrix q y * (pottsMatrix q y)ᴴ) a b =
      ∑ k, (if a = k then y else 1) * (if b = k then conj y else 1) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, pottsMatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  by_cases h : b = k <;> simp [h]

/-- If `|y| = 1` then `y ȳ = 1`. -/
theorem mul_conj_eq_one_of_norm {y : ℂ} (hy : ‖y‖ = 1) : y * conj y = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]
  simp

/-- A unimodular root of `y² + (q - 2) y + 1` forces `q ≤ 4`: its real part is
`1 - q/2` and at least `-1`. -/
theorem le_four_of_norm_eq_one {y : ℂ} (hy : ‖y‖ = 1)
    (h : y ^ 2 + ((q : ℂ) - 2) * y + 1 = 0) : q ≤ 4 := by
  have h' := (orth_iff_quadratic (mul_conj_eq_one_of_norm hy)).mpr h
  have hre := congrArg Complex.re h'
  simp only [add_re, sub_re, natCast_re, conj_re, zero_re] at hre
  have h2 : (2 : ℂ).re = 2 := by norm_num
  rw [h2] at hre
  have hle := (abs_le.mp (Complex.abs_re_le_norm y)).1
  rw [hy] at hle
  have : (q : ℝ) ≤ 4 := by linarith
  exact_mod_cast this

/-- For `|y| = 1`, the rows of `P_q(y)` are pairwise orthogonal exactly when
`y² + (q - 2) y + 1 = 0`; then `P_q(y)` is a Hadamard matrix. -/
theorem pottsMatrix_isHadamard {y : ℂ} (hq : q ≠ 0) (hy : ‖y‖ = 1)
    (h : y ^ 2 + ((q : ℂ) - 2) * y + 1 = 0) : (pottsMatrix q y).IsHadamard := by
  have hyy := mul_conj_eq_one_of_norm hy
  have horth := (orth_iff_quadratic hyy).mpr h
  refine IsHadamard.of_mul_conjTranspose (fun a b => ?_) ?_ ?_
  · rw [pottsMatrix_apply]
    split_ifs
    · rw [Unitary.mem_iff]
      exact ⟨by rw [mul_comm]; exact hyy, hyy⟩
    · exact one_mem _
  · ext a b
    rw [pottsMatrix_mul_conjTranspose_apply, Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [sum_ite_mul_ite_self, hyy]
      simp
    · rw [sum_ite_mul_ite_of_ne hab, horth]
      simp [hab]
  · rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero' (Nat.cast_ne_zero.mpr hq)

/-- **Lemma 46.1** (the Potts matrices that are Hadamard matrices), over the
complex numbers. For `q ≥ 2` and a complex number `y`, the Potts matrix `P_q(y)`
is a nonzero multiple of a Hadamard matrix if and only if `(q, y)` is one of
`(2, i)`, `(2, -i)`, `(3, ω)`, `(3, ω²)` and `(4, -1)`, for a primitive cube root
of unity `ω`. -/
theorem pottsMatrix_hadamardMultiple_iff {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hq : 2 ≤ q)
    (y : ℂ) :
    (∃ c : ℂ, c ≠ 0 ∧ ∃ H : Matrix (Fin q) (Fin q) ℂ, H.IsHadamard ∧ pottsMatrix q y = c • H) ↔
      PottsHadamardPair Complex.I ω q y := by
  rw [← quadratic_iff_pottsHadamardPair Complex.I_sq (sq_add_self_add_one_of_isPrimitiveRoot hω)]
  constructor
  · rintro ⟨c, _, H, hH, hP⟩
    have hnorm : ∀ a b, ‖pottsMatrix q y a b‖ = ‖c‖ := by
      intro a b
      rw [hP, Matrix.smul_apply, smul_eq_mul, norm_mul, CStarRing.norm_of_mem_unitary (hH.apply_mem a b),
        mul_one]
    let a0 : Fin q := ⟨0, by omega⟩
    let a1 : Fin q := ⟨1, by omega⟩
    have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    have hc : ‖c‖ = 1 := by
      have := hnorm a0 a1
      rw [pottsMatrix_apply, ite_eq_right h01, norm_one] at this
      exact this.symm
    have hy : ‖y‖ = 1 := by
      have := hnorm a0 a0
      rw [pottsMatrix_apply, ite_eq_left rfl, hc] at this
      exact this
    have horth : (pottsMatrix q y * (pottsMatrix q y)ᴴ) a0 a1 = 0 := by
      rw [hP, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hH.mul_conjTranspose]
      simp [one_apply_ne h01]
    rw [pottsMatrix_mul_conjTranspose_apply, sum_ite_mul_ite_of_ne h01] at horth
    have hquad := (orth_iff_quadratic (mul_conj_eq_one_of_norm hy)).mp horth
    exact ⟨⟨hq, le_four_of_norm_eq_one hy hquad⟩, hquad⟩
  · rintro ⟨⟨h2, h4⟩, h⟩
    have hy : ‖y‖ = 1 := by
      have hne : y ≠ 0 := by
        rintro rfl
        simp at h
      have hq' : PottsHadamardPair Complex.I ω q y :=
        (quadratic_iff_pottsHadamardPair Complex.I_sq (sq_add_self_add_one_of_isPrimitiveRoot hω) y).mp
          ⟨⟨h2, h4⟩, h⟩
      rcases hq' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp
      · simp
      · exact hω.norm'_eq_one (by norm_num)
      · rw [norm_pow, hω.norm'_eq_one (by norm_num), one_pow]
      · simp
    exact ⟨1, one_ne_zero, pottsMatrix q y, pottsMatrix_isHadamard (by omega) hy h,
      (one_smul _ _).symm⟩

/-- **Lemma 46.1**, with the two cube roots named: for `q ≥ 2` and complex `y`,
`P_q(y)` is a nonzero multiple of a Hadamard matrix if and only if `q = 2` and
`y = ±i`, or `q = 3` and `y` is a primitive cube root of unity, or `q = 4` and
`y = -1`. -/
theorem pottsMatrix_hadamardMultiple_iff' {q : ℕ} (hq : 2 ≤ q) (y : ℂ) :
    (∃ c : ℂ, c ≠ 0 ∧ ∃ H : Matrix (Fin q) (Fin q) ℂ, H.IsHadamard ∧ pottsMatrix q y = c • H) ↔
      (q = 2 ∧ (y = Complex.I ∨ y = -Complex.I)) ∨ (q = 3 ∧ IsPrimitiveRoot y 3) ∨
        (q = 4 ∧ y = -1) := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  rw [pottsMatrix_hadamardMultiple_iff hω hq]
  have hprim : ∀ z : ℂ, IsPrimitiveRoot z 3 ↔ z = ω ∨ z = ω ^ 2 := by
    intro z
    constructor
    · intro hz
      have h' : (z - ω) * (z - ω ^ 2) = 0 := by
        linear_combination sq_add_self_add_one_of_isPrimitiveRoot hz +
          (ω - 1 - z) * sq_add_self_add_one_of_isPrimitiveRoot hω
      rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl (sub_eq_zero.mp h')
      · exact Or.inr (sub_eq_zero.mp h')
    · rintro (rfl | rfl)
      · exact hω
      · exact hω.pow_of_coprime 2 (by norm_num)
  simp only [PottsHadamardPair, hprim]
  tauto

end Complex

/-! ### Over the algebraic numbers, with the paper's Hadamard matrices -/

section Qbar

open SymPlGH.Classification PlanarCounting.Statement

variable {q : ℕ}

theorem isRootOfUnity_ne_zero {z : Qbar} (hz : IsRootOfUnity z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn, h⟩ := hz
  rw [zero_pow hn.ne'] at h
  exact zero_ne_one h

theorem isRootOfUnity_div {z w : Qbar} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z / w) := by
  obtain ⟨n, hn, hzn⟩ := hz
  obtain ⟨m, hm, hwm⟩ := hw
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [div_pow, pow_mul, hzn, one_pow, mul_comm, pow_mul, hwm, one_pow, div_one]

/-- The inner product `∑ₖ P a k (P b k)⁻¹` of two rows of `P_q(y)`. -/
theorem pottsMatrix_inv_sum (y : Qbar) (a b : Fin q) :
    ∑ k, pottsMatrix q y a k * (pottsMatrix q y b k)⁻¹ =
      ∑ k, (if a = k then y else 1) * (if b = k then y⁻¹ else 1) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pottsMatrix_apply, pottsMatrix_apply]
  congr 1
  split_ifs <;> simp

/-- **Lemma 46.1** (the Potts matrices that are Hadamard matrices), with the
paper's Hadamard matrices over the algebraic numbers (entries roots of unity and
`H H* = q I`). For `q ≥ 2`, `P_q(y)` is a nonzero multiple of a Hadamard matrix
if and only if `(q, y)` is one of `(2, i)`, `(2, -i)`, `(3, ω)`, `(3, ω²)` and
`(4, -1)`, for a square root `i` of `-1` and a primitive cube root of unity `ω`. -/
theorem pottsMatrix_hadamardMultiple_iff_qbar {i ω : Qbar} (hi : i ^ 2 = -1)
    (hω : IsPrimitiveRoot ω 3) (hq : 2 ≤ q) (y : Qbar) :
    (∃ c : Qbar, c ≠ 0 ∧ ∃ H : Fin q → Fin q → Qbar,
        IsHadamard H ∧ ∀ a b, pottsMatrix q y a b = c * H a b) ↔
      PottsHadamardPair i ω q y := by
  rw [← quadratic_iff_pottsHadamardPair hi (sq_add_self_add_one_of_isPrimitiveRoot hω)]
  constructor
  · rintro ⟨c, hc, H, ⟨hroot, horth⟩, hP⟩
    let a0 : Fin q := ⟨0, by omega⟩
    let a1 : Fin q := ⟨1, by omega⟩
    have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    have hH : ∀ a b, H a b = c⁻¹ * pottsMatrix q y a b := by
      intro a b
      rw [hP, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hy00 : y = c * H a0 a0 := by rw [← hP, pottsMatrix_apply, ite_eq_left rfl]
    have hy01 : 1 = c * H a0 a1 := by rw [← hP, pottsMatrix_apply, ite_eq_right h01]
    have hyne : y ≠ 0 := by
      rw [hy00]; exact mul_ne_zero hc (isRootOfUnity_ne_zero (hroot a0 a0))
    have hyroot : IsRootOfUnity y := by
      have : y = H a0 a0 / H a0 a1 := by
        rw [eq_div_iff (isRootOfUnity_ne_zero (hroot a0 a1)), hy00, mul_assoc]
        nth_rewrite 2 [← mul_one (H a0 a0)]
        rw [hy01]
        ring
      rw [this]
      exact isRootOfUnity_div (hroot a0 a0) (hroot a0 a1)
    have h := horth a0 a1
    rw [ite_eq_right h01] at h
    have hsum : ∑ k, H a0 k * (H a1 k)⁻¹ =
        ∑ k, pottsMatrix q y a0 k * (pottsMatrix q y a1 k)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH, hH, mul_inv, inv_inv]
      field_simp
    rw [hsum, pottsMatrix_inv_sum, sum_ite_mul_ite_of_ne h01] at h
    have hquad := (orth_iff_quadratic (mul_inv_cancel₀ hyne)).mp h
    refine ⟨⟨hq, ?_⟩, hquad⟩
    -- an embedding into the complex numbers sends `y` to a unimodular root
    let φ : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
    obtain ⟨n, hn, hyn⟩ := hyroot
    have hz : ‖φ y‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hyn, map_one]) hn.ne'
    have hzq : (φ y) ^ 2 + ((q : ℂ) - 2) * φ y + 1 = 0 := by
      have := congrArg φ hquad
      simpa [map_add, map_mul, map_pow, map_sub, map_natCast, map_ofNat] using this
    exact le_four_of_norm_eq_one hz hzq
  · rintro ⟨⟨h2, h4⟩, h⟩
    have hpair : PottsHadamardPair i ω q y :=
      (quadratic_iff_pottsHadamardPair hi (sq_add_self_add_one_of_isPrimitiveRoot hω) y).mp ⟨⟨h2, h4⟩, h⟩
    have hyroot : IsRootOfUnity y := by
      rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨4, by norm_num, by rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; norm_num⟩
      · exact ⟨4, by norm_num, by
          rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, hi]; norm_num⟩
      · exact ⟨3, by norm_num, hω.pow_eq_one⟩
      · exact ⟨3, by norm_num, by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]⟩
      · exact ⟨2, by norm_num, by norm_num⟩
    have hyne := isRootOfUnity_ne_zero hyroot
    have horth := (orth_iff_quadratic (mul_inv_cancel₀ hyne)).mpr h
    refine ⟨1, one_ne_zero, pottsMatrix q y, ⟨fun a b => ?_, fun a b => ?_⟩,
      fun a b => (one_mul _).symm⟩
    · rw [pottsMatrix_apply]
      split_ifs
      · exact hyroot
      · exact ⟨1, one_pos, one_pow 1⟩
    · rw [pottsMatrix_inv_sum]
      by_cases hab : a = b
      · subst hab
        rw [sum_ite_mul_ite_self, mul_inv_cancel₀ hyne, ite_eq_left rfl]
        ring
      · rw [sum_ite_mul_ite_of_ne hab, horth, ite_eq_right hab]

end Qbar

end SymPlGH.Paper.Potts
