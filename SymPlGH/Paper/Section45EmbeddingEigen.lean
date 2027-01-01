module

public import SymPlGH.Paper.Section45EmbeddingRoots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Polynomial.Vieta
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
public import Mathlib.Algebra.EuclideanDomain.Int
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
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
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
# The numbers of a solution are eigenvalues (Lemma 45.3)

Let `W i j l = r c_{ij}^l` be the integers of the multiplication table times `r`, of absolute
value at most `v`, and let `ε` be a solution of `r ε_i ε_j = ∑_l W i j l ε_l` with `ε ≠ 0`. With
`C_i` the matrix of the entries `c_{ij}^l`, put `A_i = r (C_i ⊗ I + I ⊗ C_i)`,
`K_i = r (C_i ⊗ I - I ⊗ C_i)` and `A'_i = [[0, -K_i], [K_i, 0]]`, integer matrices of the orders
`n²`, `n²` and `2n²`. For `z = ε ⊗ ε̄` we have `A_i z = 2r Re(ε_i) z` and
`A'_i (z, iz) = 2r Im(ε_i) (z, iz)`. So `2r Re ε_i` and `2r Im ε_i` are roots of the
characteristic polynomials of `A_i` and `A'_i` (`charpoly_re`, `charpoly_im`), which do not
depend on the solution. Every row of these matrices has entries whose absolute values have a sum
of at most `2nv`; so every eigenvalue has absolute value at most `2nv` (Gershgorin), and by
Vieta the coefficients satisfy `|q_k| ≤ C(N, k) (2nv)^(N-k)` (`coeffBound_charpoly`).
-/

@[expose] public section

open Polynomial Matrix
open scoped ComplexConjugate

namespace SymPlGH.Paper.EmbeddingBound

/-! ### Gershgorin and Vieta -/

/-- **Gershgorin's bound.** -/
theorem norm_le_of_eigen {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) {v : ι → ℂ} (hv : v ≠ 0)
    {μ : ℂ} (h : M *ᵥ v = μ • v) {Λ : ℝ} (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ Λ) : ‖μ‖ ≤ Λ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨i₀, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.2 hi₀) (hi i₀ (Finset.mem_univ _))
  have e := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  have : ‖μ‖ * ‖v i‖ ≤ Λ * ‖v i‖ := by
    rw [← norm_mul, ← e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖M i j * v j‖ ≤ ∑ j, ‖M i j‖ * ‖v i‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
      _ = (∑ j, ‖M i j‖) * ‖v i‖ := by rw [Finset.sum_mul]
      _ ≤ Λ * ‖v i‖ := mul_le_mul_of_nonneg_right (hrow i) hvi.le
  exact le_of_mul_le_mul_right this hvi

/-- The elementary symmetric functions of numbers of absolute value at most `Λ`. -/
theorem norm_esymm_le (s : Multiset ℂ) (j : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs : ∀ x ∈ s, ‖x‖ ≤ Λ) :
    ‖s.esymm j‖ ≤ (Multiset.card s).choose j * Λ ^ j := by
  unfold Multiset.esymm
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have hle : ∀ t ∈ s.powersetCard j, (norm ∘ Multiset.prod) t ≤ Λ ^ j := by
    intro t ht
    obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.1 ht
    simp only [Function.comp_apply]
    have h1 : ‖t.prod‖₊ ≤ Λ.toNNReal ^ Multiset.card t := by
      have e := RootSeparation.nnnorm_multiset_prod t id
      rw [Multiset.map_id] at e
      rw [e]
      have := Multiset.prod_le_pow_card (t.map fun x => ‖id x‖₊) Λ.toNNReal
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hΛ]
          exact hs x (Multiset.subset_of_le hts hx))
      rwa [Multiset.card_map] at this
    rw [htc] at h1
    have := NNReal.coe_le_coe.2 h1
    simpa only [coe_nnnorm, NNReal.coe_pow, Real.coe_toNNReal _ hΛ] using this
  calc ((s.powersetCard j).map (norm ∘ Multiset.prod)).sum
      ≤ ((s.powersetCard j).map fun _ => Λ ^ j).sum := Multiset.sum_map_le_sum_map _ _ hle
    _ = (Multiset.card s).choose j * Λ ^ j := by
      rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard, nsmul_eq_mul]

/-- **The characteristic polynomial of an integer matrix whose rows have absolute sums at most
`Λ`** satisfies the coefficient bound. -/
theorem coeffBound_charpoly {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (Λ : ℕ)
    (hrow : ∀ i, ∑ j, (M i j).natAbs ≤ Λ) :
    CoeffBound (fun k => M.charpoly.coeff k) (Fintype.card ι) Λ := by
  have hmon := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  refine ⟨by rw [← hdeg]; exact hmon.coeff_natDegree, fun k hk => ?_⟩
  set f := Int.castRingHom ℂ
  set P := M.charpoly.map f
  have hP : P = (M.map f).charpoly := (charpoly_map M f).symm
  have hPm : P.Monic := hmon.map f
  have hPd : P.natDegree = Fintype.card ι := by rw [hmon.natDegree_map f, hdeg]
  have hsplit : P.Splits := IsAlgClosed.splits _
  have hcard : Multiset.card P.roots = P.natDegree := (hsplit.natDegree_eq_card_roots).symm
  -- the roots are bounded by `Λ`
  have hroots : ∀ x ∈ P.roots, ‖x‖ ≤ Λ := by
    intro x hx
    have hx' := (mem_roots hPm.ne_zero).1 hx
    rw [IsRoot.def, hP, eval_charpoly] at hx'
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hx'
    have heig : (M.map f) *ᵥ w = x • w := by
      rw [sub_mulVec] at hw0
      have : Matrix.scalar ι x *ᵥ w = x • w := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [this, sub_eq_zero] at hw0
      exact hw0.symm
    refine norm_le_of_eigen (M.map f) hw heig fun i => ?_
    have := hrow i
    have h' : (∑ j, ((M i j).natAbs : ℝ)) ≤ Λ := by exact_mod_cast this
    refine le_trans (le_of_eq ?_) h'
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, Matrix.map_apply, Nat.cast_natAbs]
  have hkP : k ≤ P.natDegree := by rw [hPd]; exact hk
  have hc := coeff_eq_esymm_roots_of_card hcard hkP
  rw [hPm.leadingCoeff, one_mul, coeff_map] at hc
  have hn : ‖((M.charpoly.coeff k : ℤ) : ℂ)‖ ≤
      (Fintype.card ι).choose k * (Λ : ℝ) ^ (Fintype.card ι - k) := by
    have : f (M.charpoly.coeff k) = ((M.charpoly.coeff k : ℤ) : ℂ) := rfl
    rw [← this, hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := norm_esymm_le P.roots (P.natDegree - k) (Nat.cast_nonneg Λ) hroots
    rw [hcard, hPd] at this
    rw [hPd]
    rwa [Nat.choose_symm hk] at this
  rw [Complex.norm_intCast] at hn
  have : ((M.charpoly.coeff k).natAbs : ℝ) ≤ ((Fintype.card ι).choose k * Λ ^ (Fintype.card ι - k) : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hn
  exact_mod_cast this

/-- **An eigenvalue of an integer matrix is a root of its characteristic polynomial.** -/
theorem sum_coeff_charpoly_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    {w : ι → ℂ} (hw : w ≠ 0) {μ : ℂ} (h : (M.map (Int.castRingHom ℂ)) *ᵥ w = μ • w) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), ((M.charpoly.coeff k : ℤ) : ℂ) * μ ^ k = 0 := by
  set f := Int.castRingHom ℂ
  have hmon := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  have hev : (M.charpoly.map f).eval μ = 0 := by
    rw [← charpoly_map, eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
    rw [sub_mulVec, h]
    have : Matrix.scalar ι μ *ᵥ w = μ • w := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [this, sub_self]
  rw [eval_eq_sum_range, hmon.natDegree_map f, hdeg] at hev
  simpa [coeff_map, f] using hev

/-! ### The matrices of the multiplication table -/

variable {n : ℕ} (W : ℕ → ℕ → ℕ → ℤ)

/-- `A_i = r (C_i ⊗ I + I ⊗ C_i)` on `Fin n × Fin n`. -/
def matA (i : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ := fun p p' =>
  (if p.2 = p'.2 then W i p.1 p'.1 else 0) + (if p.1 = p'.1 then W i p.2 p'.2 else 0)

/-- `K_i = r (C_i ⊗ I - I ⊗ C_i)`. -/
def matK (i : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ := fun p p' =>
  (if p.2 = p'.2 then W i p.1 p'.1 else 0) - (if p.1 = p'.1 then W i p.2 p'.2 else 0)

/-- `A'_i = [[0, -K_i], [K_i, 0]]`. -/
def matA' (i : ℕ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℤ :=
  Matrix.fromBlocks 0 (-matK (n := n) W i) (matK W i) 0

variable {W} {v : ℕ} (hv : ∀ i j l, (W i j l).natAbs ≤ v)
include hv

theorem rowSum_le (i : ℕ) (p : Fin n × Fin n) (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    ∑ p' : Fin n × Fin n, ((if p.2 = p'.2 then W i p.1 p'.1 else 0) +
      sgn * (if p.1 = p'.1 then W i p.2 p'.2 else 0)).natAbs ≤ 2 * n * v := by
  have h1 : ∀ p' : Fin n × Fin n, ((if p.2 = p'.2 then W i p.1 p'.1 else 0) +
      sgn * (if p.1 = p'.1 then W i p.2 p'.2 else 0)).natAbs ≤
      (if p.2 = p'.2 then (W i p.1 p'.1).natAbs else 0) +
        (if p.1 = p'.1 then (W i p.2 p'.2).natAbs else 0) := by
    intro p'
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · split_ifs <;> simp
    · rcases hs with rfl | rfl <;> split_ifs <;> simp
  refine (Finset.sum_le_sum fun p' _ => h1 p').trans ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e1 : ∑ x : Fin n, ∑ y : Fin n, (if p.2 = y then (W i p.1 x).natAbs else 0) =
      ∑ x : Fin n, (W i p.1 x).natAbs := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have e2 : ∑ x : Fin n, ∑ y : Fin n, (if p.1 = x then (W i p.2 y).natAbs else 0) =
      ∑ y : Fin n, (W i p.2 y).natAbs := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [e1, e2]
  have h2 : 2 * n * v = n * v + n * v := by ring
  have b1 : ∑ x : Fin n, (W i p.1 x).natAbs ≤ n * v := by
    calc _ ≤ ∑ _x : Fin n, v := Finset.sum_le_sum fun x _ => hv _ _ _
      _ = n * v := by simp
  have b2 : ∑ x : Fin n, (W i p.2 x).natAbs ≤ n * v := by
    calc _ ≤ ∑ _x : Fin n, v := Finset.sum_le_sum fun x _ => hv _ _ _
      _ = n * v := by simp
  omega

theorem rowSum_matA (i : ℕ) (p : Fin n × Fin n) :
    ∑ p', (matA W i p p').natAbs ≤ 2 * n * v := by
  have := rowSum_le hv i p 1 (Or.inl rfl)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p' _ => ?_) this
  simp only [matA, one_mul]

theorem rowSum_matK (i : ℕ) (p : Fin n × Fin n) :
    ∑ p', (matK W i p p').natAbs ≤ 2 * n * v := by
  have := rowSum_le hv i p (-1) (Or.inr rfl)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p' _ => ?_) this
  simp only [matK]
  congr 1
  ring

theorem rowSum_matA' (i : ℕ) (p : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    ∑ p', (matA' W i p p').natAbs ≤ 2 * n * v := by
  rcases p with p | p
  · have := rowSum_matK hv i p
    simpa [matA', Fintype.sum_sum_type] using this
  · have := rowSum_matK hv i p
    simpa [matA', Fintype.sum_sum_type] using this

omit hv

/-! ### The eigenvectors -/

variable {r : ℕ} {ε : ℕ → ℂ}
  (hsys : ∀ i j, i < n → j < n → (r : ℂ) * (ε i * ε j) = ∑ l ∈ Finset.range n, (W i j l : ℂ) * ε l)

/-- The vector `z = ε ⊗ ε̄`. -/
def zvec (ε : ℕ → ℂ) : Fin n × Fin n → ℂ := fun p => ε p.1 * conj (ε p.2)

theorem zvec_ne_zero {l : ℕ} (hl : l < n) (hε : ε l ≠ 0) : zvec (n := n) ε ≠ 0 := by
  intro h
  have := congrFun h (⟨l, hl⟩, ⟨l, hl⟩)
  simp only [zvec, Pi.zero_apply, Complex.mul_conj] at this
  have h2 : Complex.normSq (ε l) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  exact h2 (by exact_mod_cast this)

include hsys

theorem sum_W (i : ℕ) (hi : i < n) (a b : Fin n) :
    ∑ l : Fin n, (W i a l : ℂ) * ε l = r * (ε i * ε a) := by
  rw [hsys i a hi a.2, Fin.sum_univ_eq_sum_range (fun l => (W i a l : ℂ) * ε l)]

theorem sum_first (i : ℕ) (hi : i < n) (p : Fin n × Fin n) :
    ∑ p' : Fin n × Fin n, (if p.2 = p'.2 then (W i p.1 p'.1 : ℂ) else 0) * zvec ε p' =
      r * (ε i * ε p.1) * conj (ε p.2) := by
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin n, ∑ y : Fin n, (if p.2 = y then (W i p.1 x : ℂ) else 0) * zvec ε (x, y) =
      (W i p.1 x : ℂ) * (ε x * conj (ε p.2)) := by
    intro x
    simp only [ite_mul, zero_mul, zvec]
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun x _ => this x, ← sum_W hsys i hi p.1 p.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem sum_second (i : ℕ) (hi : i < n) (p : Fin n × Fin n) :
    ∑ p' : Fin n × Fin n, (if p.1 = p'.1 then (W i p.2 p'.2 : ℂ) else 0) * zvec ε p' =
      ε p.1 * conj (r * (ε i * ε p.2)) := by
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => Finset.sum_ite_eq _ _ _]
  simp only [Finset.mem_univ, if_true, zvec]
  rw [← sum_W hsys i hi p.2 p.2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_intCast]
  ring

omit hsys in
theorem map_matA_apply (i : ℕ) (p p' : Fin n × Fin n) :
    (matA W i).map (Int.castRingHom ℂ) p p' =
      (if p.2 = p'.2 then (W i p.1 p'.1 : ℂ) else 0) + (if p.1 = p'.1 then (W i p.2 p'.2 : ℂ) else 0) := by
  simp only [Matrix.map_apply, matA, eq_intCast]
  split_ifs <;> simp

omit hsys in
theorem map_matK_apply (i : ℕ) (p p' : Fin n × Fin n) :
    (matK W i).map (Int.castRingHom ℂ) p p' =
      (if p.2 = p'.2 then (W i p.1 p'.1 : ℂ) else 0) - (if p.1 = p'.1 then (W i p.2 p'.2 : ℂ) else 0) := by
  simp only [Matrix.map_apply, matK, eq_intCast]
  split_ifs <;> simp

theorem matA_eigen (i : ℕ) (hi : i < n) :
    (matA W i).map (Int.castRingHom ℂ) *ᵥ zvec ε =
      ((2 * r * (ε i).re : ℝ) : ℂ) • zvec (n := n) ε := by
  ext p
  simp only [Matrix.mulVec, dotProduct, map_matA_apply, add_mul, Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul]
  rw [sum_first hsys i hi p, sum_second hsys i hi p, map_mul, map_mul, map_natCast]
  have hre : ((2 * r * (ε i).re : ℝ) : ℂ) = r * (ε i + conj (ε i)) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [hre]
  simp only [zvec]
  ring

theorem matK_eigen (i : ℕ) (hi : i < n) :
    (matK W i).map (Int.castRingHom ℂ) *ᵥ zvec ε =
      (r * (ε i - conj (ε i))) • zvec (n := n) ε := by
  ext p
  simp only [Matrix.mulVec, dotProduct, map_matK_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.smul_apply, smul_eq_mul]
  rw [sum_first hsys i hi p, sum_second hsys i hi p, map_mul, map_mul, map_natCast]
  simp only [zvec]
  ring

/-- The vector `(z, iz)`. -/
def zvec' (ε : ℕ → ℂ) : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℂ :=
  Sum.elim (zvec ε) fun p => Complex.I * zvec ε p

theorem matA'_eigen (i : ℕ) (hi : i < n) :
    (matA' W i).map (Int.castRingHom ℂ) *ᵥ zvec' ε =
      ((2 * r * (ε i).im : ℝ) : ℂ) • zvec' (n := n) ε := by
  have hK := matK_eigen hsys i hi
  have him : (r : ℂ) * (ε i - conj (ε i)) = Complex.I * ((2 * r * (ε i).im : ℝ) : ℂ) := by
    rw [Complex.sub_conj]; push_cast; ring
  have hKp : ∀ p, ∑ q, (Int.castRingHom ℂ) (matK (n := n) W i p q) * zvec ε q =
      (r * (ε i - conj (ε i))) * zvec ε p := by
    intro p
    have := congrFun hK p
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  ext p
  rcases p with p | p
  · rw [Pi.smul_apply, smul_eq_mul]
    change ∑ q, (Int.castRingHom ℂ) (matA' (n := n) W i (Sum.inl p) q) * zvec' ε q = _
    rw [Fintype.sum_sum_type]
    simp only [matA', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      Matrix.neg_apply, map_zero, map_neg, zero_mul, Finset.sum_const_zero, zero_add, zvec',
      Sum.elim_inl, Sum.elim_inr, neg_mul]
    have e : ∑ x, (Int.castRingHom ℂ) (matK (n := n) W i p x) * (Complex.I * zvec ε x) =
        Complex.I * ∑ x, (Int.castRingHom ℂ) (matK (n := n) W i p x) * zvec ε x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_neg_distrib, e, hKp p, him]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [Pi.smul_apply, smul_eq_mul]
    change ∑ q, (Int.castRingHom ℂ) (matA' (n := n) W i (Sum.inr p) q) * zvec' ε q = _
    rw [Fintype.sum_sum_type]
    simp only [matA', Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero, zvec', Sum.elim_inl, Sum.elim_inr]
    rw [hKp p, him]
    ring

omit hsys in
theorem zvec'_ne_zero {l : ℕ} (hl : l < n) (hε : ε l ≠ 0) : zvec' (n := n) ε ≠ 0 := by
  intro h
  apply zvec_ne_zero (n := n) hl hε
  funext p
  exact congrFun h (Sum.inl p)

/-- **The real part of a solution is a root of the characteristic polynomial of `A_i`.** -/
theorem charpoly_re (i : ℕ) (hi : i < n) {l : ℕ} (hl : l < n) (hε : ε l ≠ 0) :
    ∑ k ∈ Finset.range (n * n + 1), ((matA (n := n) W i).charpoly.coeff k : ℝ) * (2 * r * (ε i).re) ^ k
      = 0 := by
  have h := sum_coeff_charpoly_eq_zero (matA W i) (zvec_ne_zero hl hε) (matA_eigen hsys i hi)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.zero_re] at this
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
  rw [← Complex.ofReal_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The imaginary part of a solution is a root of the characteristic polynomial of `A'_i`.** -/
theorem charpoly_im (i : ℕ) (hi : i < n) {l : ℕ} (hl : l < n) (hε : ε l ≠ 0) :
    ∑ k ∈ Finset.range (2 * (n * n) + 1),
      ((matA' (n := n) W i).charpoly.coeff k : ℝ) * (2 * r * (ε i).im) ^ k = 0 := by
  have h := sum_coeff_charpoly_eq_zero (matA' W i) (zvec'_ne_zero hl hε) (matA'_eigen hsys i hi)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← two_mul] at h
  have := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.zero_re] at this
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
  rw [← Complex.ofReal_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]

end SymPlGH.Paper.EmbeddingBound
