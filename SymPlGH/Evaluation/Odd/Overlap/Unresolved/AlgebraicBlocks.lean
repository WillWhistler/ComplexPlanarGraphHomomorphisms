module

public import SymPlGH.Algebra.Super.MinimalProjectionK

/-!
# Block idempotents separated by algebraic Hermitian elements are algebraic

Lemma 15.21, with the field of Theorem 15.22 (a resolution
is read over an overfield of the record field holding its block idempotents).

Let `z_e` be pairwise orthogonal idempotents summing to `1`. A combination `H = ∑ λ_e z_e` acts by
`p(H) = ∑ p(λ_e) z_e` (`aeval_combo`). If `H` is self-adjoint with algebraic entries, its spectral
projections (`exists_spectralK`) are the sums `∑_{λ_e = μ} z_e`, with algebraic
entries (`spectral_block`). If finitely many such `H_j` separate the indices, every `z_d` is a
product of spectral projections and has algebraic entries (`blocks_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix Polynomial
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (z : Fin r → Matrix n n ℂ)

/-- Pairwise orthogonal idempotents summing to `1`. -/
structure IsIdemFamily : Prop where
  mul : ∀ d e, z d * z e = if d = e then z d else 0
  sum : ∑ d, z d = 1

variable {z}

/-- Combinations of orthogonal idempotents multiply coefficientwise. -/
theorem IsIdemFamily.mul_combo (hz : IsIdemFamily z) (a b : Fin r → ℂ) :
    (∑ e, a e • z e) * (∑ e, b e • z e) = ∑ e, (a e * b e) • z e := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single e]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hz.mul]; simp [smul_smul]
  · intro d _ hd
    rw [Matrix.smul_mul, Matrix.mul_smul, hz.mul]; simp [Ne.symm hd]
  · simp

/-- Powers of a combination of orthogonal idempotents are coefficientwise powers. -/
theorem IsIdemFamily.pow_combo (hz : IsIdemFamily z) (a : Fin r → ℂ) (k : ℕ) :
    (∑ e, a e • z e) ^ k = ∑ e, (a e ^ k) • z e := by
  induction k with
  | zero => simp [← hz.sum]
  | succ k ih => rw [pow_succ, ih, hz.mul_combo]; simp [pow_succ]

/-- A polynomial evaluated at a combination of orthogonal idempotents is evaluated coefficientwise. -/
theorem IsIdemFamily.aeval_combo (hz : IsIdemFamily z) (a : Fin r → ℂ) (p : ℂ[X]) :
    aeval (∑ e, a e • z e) p = ∑ e, (p.eval (a e)) • z e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | monomial k c =>
    rw [aeval_monomial, hz.pow_combo, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_smul, eval_monomial]
/-- The combination `∑ c_e z_e`. -/
def combo (z : Fin r → Matrix n n ℂ) (c : Fin r → ℂ) : Matrix n n ℂ := ∑ e, c e • z e

/-- Multiplying a combination by one idempotent extracts its coefficient. -/
theorem IsIdemFamily.mul_extract (hz : IsIdemFamily z) (c : Fin r → ℂ) (e : Fin r) :
    z e * combo z c = c e • z e := by
  unfold combo
  rw [Finset.mul_sum, Finset.sum_eq_single e]
  · rw [Matrix.mul_smul, hz.mul]; simp
  · intro d _ hd; rw [Matrix.mul_smul, hz.mul]; simp [Ne.symm hd]
  · simp

/-- Coefficients of a combination of orthogonal idempotents are determined at the nonzero
    idempotents. -/
theorem IsIdemFamily.coeff_eq (hz : IsIdemFamily z) {c c' : Fin r → ℂ} (h : combo z c = combo z c')
    (e : Fin r) (he : z e ≠ 0) : c e = c' e := by
  have := congrArg (z e * ·) h
  simp only [hz.mul_extract] at this
  by_contra hc
  apply he
  have h2 : (c e - c' e) • z e = 0 := by rw [sub_smul, this, sub_self]
  rwa [smul_eq_zero, or_iff_right (sub_ne_zero.mpr hc)] at h2

/-- A product of combinations of orthogonal idempotents is the combination of the products of the
    coefficients. -/
theorem IsIdemFamily.list_prod (hz : IsIdemFamily z) (l : List (Fin r → ℂ)) :
    (l.map (combo z)).prod = combo z (fun e => (l.map (· e)).prod) := by
  induction l with
  | nil => simp [combo, ← hz.sum]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold combo
    rw [hz.mul_combo]
    simp

open Algebra.Super in
/-- **Spectral projections of an algebraic self-adjoint combination are algebraic block sums.** -/
theorem spectral_block (hz : IsIdemFamily z) (a : Fin r → ℂ) (hH : (combo z a)ᴴ = combo z a)
    (hK : KMat GoodField.algebraic (combo z a)) (d : Fin r) (hd : z d ≠ 0) :
    KMat GoodField.algebraic (combo z fun e => if a e = a d then 1 else 0) := by
  classical
  obtain ⟨s, P, hpoly, idem, -, hsum, heig⟩ :=
    exists_spectralK GoodField.algebraic (combo z a) hH hK
  choose! p hpK hpP using hpoly
  -- the coefficients of the spectral projections
  have hP : ∀ μ ∈ s, P μ = combo z fun e => (p μ).eval (a e) := by
    intro μ hμ; rw [hpP μ hμ]; exact hz.aeval_combo a (p μ)
  have vals : ∀ μ ∈ s, ∀ e, z e ≠ 0 →
      ((p μ).eval (a e) * (p μ).eval (a e) = (p μ).eval (a e)) ∧
        ((p μ).eval (a e) * (a e - μ) = 0) := by
    intro μ hμ e he
    constructor
    · have := idem μ
      rw [hP μ hμ] at this
      unfold combo at this
      rw [hz.mul_combo] at this
      exact hz.coeff_eq this e he
    · have := heig μ
      rw [hP μ hμ] at this
      unfold combo at this
      rw [hz.mul_combo, Finset.smul_sum] at this
      simp only [smul_smul] at this
      have h' := hz.coeff_eq (c := fun f => a f * (p μ).eval (a f))
        (c' := fun f => μ * (p μ).eval (a f)) this e he
      linear_combination h'
  have total : ∀ e, z e ≠ 0 → ∑ μ ∈ s, (p μ).eval (a e) = 1 := by
    intro e he
    have h1 : ∑ μ ∈ s, P μ = combo z fun e => ∑ μ ∈ s, (p μ).eval (a e) := by
      rw [Finset.sum_congr rfl hP]
      unfold combo
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_smul]
    rw [hsum] at h1
    have h2 : (1 : Matrix n n ℂ) = combo z fun _ => 1 := by simp [combo, ← hz.sum]
    rw [h2] at h1
    exact (hz.coeff_eq h1 e he).symm
  -- every nonzero block has its eigenvalue in `s`, with coefficient `1` there
  have exact : ∀ e, z e ≠ 0 → ∀ μ ∈ s, (p μ).eval (a e) = if a e = μ then 1 else 0 := by
    intro e he μ hμ
    obtain ⟨hidem, heig'⟩ := vals μ hμ e he
    by_cases h : a e = μ
    · subst h
      simp only [ite_true]
      have hsum' := total e he
      rw [Finset.sum_eq_single (a e)] at hsum'
      · exact hsum'
      · intro ν hν hne
        obtain ⟨-, h2⟩ := vals ν hν e he
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd (sub_eq_zero.mp h3) (Ne.symm hne)
      · intro hn; exact absurd hμ hn
    · simp only [h, ite_false]
      rcases mul_eq_zero.mp heig' with h3 | h3
      · exact h3
      · exact absurd (sub_eq_zero.mp h3) h
  have mem : a d ∈ s := by
    by_contra hn
    have h0 : ∀ μ ∈ s, (p μ).eval (a d) = 0 := by
      intro μ hμ
      have hne : ¬ (a d = μ) := fun h => hn (by rw [h]; exact hμ)
      rw [exact d hd μ hμ]; simp only [hne, ite_false]
    have := total d hd
    rw [Finset.sum_eq_zero h0] at this
    exact zero_ne_one this
  have key : P (a d) = combo z fun e => if a e = a d then 1 else 0 := by
    rw [hP _ mem]
    unfold combo
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : z e = 0
    · simp [he]
    · dsimp only; rw [exact e he _ mem]
  rw [← key, hpP _ mem]
  exact KMat.aeval (fun i j => hK i j) _ (hpK _ mem)

open Algebra.Super in
omit [DecidableEq n] in
/-- A product of matrices with entries in a good field has entries in that field. -/
theorem kmat_list_prod [DecidableEq n] {F : GoodField} (l : List (Matrix n n ℂ))
    (h : ∀ x ∈ l, KMat F x) : KMat F l.prod := by
  induction l with
  | nil => exact KMat.one
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

open Algebra.Super in
/-- **Blocks separated by algebraic self-adjoint combinations are algebraic.** -/
theorem blocks_algebraic (hz : IsIdemFamily z) {m : ℕ} (a : Fin m → Fin r → ℂ)
    (hH : ∀ j, (combo z (a j))ᴴ = combo z (a j))
    (hK : ∀ j, KMat GoodField.algebraic (combo z (a j)))
    (sep : ∀ d e, z d ≠ 0 → z e ≠ 0 → d ≠ e → ∃ j, a j d ≠ a j e) (d : Fin r) :
    KMat GoodField.algebraic (z d) := by
  classical
  by_cases hd : z d = 0
  · rw [hd]; exact KMat.zero
  set l : List (Fin r → ℂ) := List.ofFn fun j => fun e => if a j e = a j d then 1 else 0
  have hprod := hz.list_prod l
  have hzd : (l.map (combo z)).prod = z d := by
    rw [hprod]
    unfold combo
    rw [Finset.sum_eq_single d]
    · have : (l.map (· d)).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        simp only [l, List.map_ofFn, List.mem_ofFn] at hx
        obtain ⟨j, rfl⟩ := hx
        simp
      dsimp only; rw [this, one_smul]
    · intro e _ he
      by_cases hze : z e = 0
      · rw [hze, smul_zero]
      · obtain ⟨j, hj⟩ := sep d e hd hze (Ne.symm he)
        have : (l.map (· e)).prod = 0 := by
          apply List.prod_eq_zero
          simp only [l, List.map_ofFn, List.mem_ofFn]
          exact ⟨j, by simp [Ne.symm hj]⟩
        dsimp only; rw [this, zero_smul]
    · simp
  rw [← hzd]
  have allK : ∀ x ∈ l.map (combo z), KMat GoodField.algebraic x := by
    intro x hx
    simp only [l, List.map_ofFn, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact spectral_block hz (a j) (hH j) (hK j) d hd
  exact kmat_list_prod _ allK

end Structure

end SymPlGH.Evaluation.Odd.Overlap
