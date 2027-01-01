module

public import SymPlGH.Core.OnePortGramProjection

/-!
# Finite rays of an orbit in the range of a positive operator

Only the positive eigenvalues on the support of the vector
enter its cyclic subspace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH

open Matrix
open scoped Classical Matrix ComplexConjugate ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Finite powers of a positive operator acting on one nonzero vector
in its range force that vector onto a positive eigenline. -/
theorem exists_positive_eigenline_of_finite_vectorRays
    (A : Matrix I I ℂ) (positive : A.PosSemidef) (v : I → ℂ)
    (live : v ≠ 0) (inRange : ∃ u, A *ᵥ u = v)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ (A ^ n *ᵥ v))).Finite) :
    ∃ mu : ℝ, 0 < mu ∧ A *ᵥ v = (mu : ℂ) • v := by
  let U : Matrix I I ℂ := positive.isHermitian.eigenvectorUnitary
  let E : Matrix I I ℂ := diagonal (fun i => (positive.isHermitian.eigenvalues i : ℂ))
  let T : Matrix I I ℂ := Uᴴ
  let w := T *ᵥ v
  have TU : T * U = 1 := Unitary.coe_star_mul_self positive.isHermitian.eigenvectorUnitary
  have UT : U * T = 1 := Unitary.coe_mul_star_self positive.isHermitian.eigenvectorUnitary
  have intertwines : T * A = E * T := by
    have factor : A = U * E * T := positive.isHermitian.spectral_theorem
    rw [factor,← mul_assoc,← mul_assoc,TU,one_mul]
  have pull (n : ℕ) : T * A ^ n = E ^ n * T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ A,← mul_assoc,ih,mul_assoc,intertwines,← mul_assoc,← pow_succ]
  have coordinates (n : ℕ) (i : I) :
      (T *ᵥ (A ^ n *ᵥ v)) i = (positive.isHermitian.eigenvalues i : ℂ) ^ n * w i := by
    rw [mulVec_mulVec,pull,← mulVec_mulVec]
    change ((E ^ n) *ᵥ w) i = _
    simp only [E,Matrix.diagonal_pow,Matrix.mulVec_diagonal,Pi.pow_apply]
  have liveW : w ≠ 0 := by
    intro dead
    apply live
    calc
      v = U *ᵥ w := by rw [show w = T *ᵥ v from rfl,mulVec_mulVec,UT,one_mulVec]
      _ = 0 := by rw [dead,mulVec_zero]
  obtain ⟨i,atI⟩ : ∃ i, w i ≠ 0 := by
    by_contra! none
    exact liveW (funext none)
  have positiveAt (j : I) (atJ : w j ≠ 0) : 0 < positive.isHermitian.eigenvalues j := by
    rcases (positive.eigenvalues_nonneg j).eq_or_lt with zero | pos
    · obtain ⟨u,hu⟩ := inRange
      apply False.elim
      apply atJ
      change (T *ᵥ v) j = 0
      rw [← hu,mulVec_mulVec,intertwines,← mulVec_mulVec]
      simp [E,Matrix.mulVec_diagonal,zero.symm]
    · exact pos
  let ray (n : ℕ) := projectiveRay ℂ (A ^ n *ᵥ v)
  have repeats : ¬ Function.Injective ray :=
    fun injective => (Set.infinite_of_injective_forall_mem injective (fun n => Set.mem_range_self n)).not_finite finite
  unfold Function.Injective at repeats
  push Not at repeats
  obtain ⟨a,b,same,different⟩ := repeats
  obtain ⟨m,n,less,same⟩ : ∃ m n, m < n ∧ ray m = ray n := by
    rcases lt_or_gt_of_ne different with h | h
    · exact ⟨a,b,h,same⟩
    · exact ⟨b,a,h,same.symm⟩
  obtain ⟨scale,scaled⟩ := (projectiveRay_eq_iff ℂ _ _).mp same
  have exponent : n = m + (n-m) := by omega
  have readPower (j : I) (atJ : w j ≠ 0) :
      (positive.isHermitian.eigenvalues j : ℂ) ^ (n-m) = (scale : ℂ) := by
    have eq := congrArg (fun z : I → ℂ => (T *ᵥ z) j) scaled
    simp only [mulVec_smul,Pi.smul_apply,coordinates] at eq
    change (scale : ℂ) * ((positive.isHermitian.eigenvalues j : ℂ) ^ m * w j) =
      (positive.isHermitian.eigenvalues j : ℂ) ^ n * w j at eq
    have factor := (congrArg (fun k => (positive.isHermitian.eigenvalues j : ℂ) ^ k) exponent).trans
      (pow_add _ _ _)
    rw [factor] at eq
    have cancelled : (scale : ℂ) * (positive.isHermitian.eigenvalues j : ℂ) ^ m =
        (positive.isHermitian.eigenvalues j : ℂ) ^ m * (positive.isHermitian.eigenvalues j : ℂ) ^ (n-m) :=
      mul_right_cancel₀ atJ (by simpa only [mul_assoc] using eq)
    apply mul_left_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr (positiveAt j atJ).ne'))
    exact cancelled.symm.trans (mul_comm _ _)
  have sameEigen (j : I) (atJ : w j ≠ 0) :
      positive.isHermitian.eigenvalues j = positive.isHermitian.eigenvalues i := by
    apply (pow_left_inj₀ (positive.eigenvalues_nonneg j) (positive.eigenvalues_nonneg i)
      (Nat.sub_ne_zero_of_lt less)).mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow,readPower j atJ,readPower i atI]
  refine ⟨positive.isHermitian.eigenvalues i,positiveAt i atI,?_⟩
  have read : T *ᵥ (A *ᵥ v) = T *ᵥ ((positive.isHermitian.eigenvalues i : ℂ) • v) := by
    ext j
    rw [mulVec_smul]
    have coord := coordinates 1 j
    rw [pow_one,pow_one] at coord
    change (T *ᵥ (A *ᵥ v)) j = (positive.isHermitian.eigenvalues i : ℂ) * w j
    rw [coord]
    by_cases atJ : w j = 0
    · simp [atJ]
    · rw [sameEigen j atJ]
  have mapped := congrArg (fun z => U *ᵥ z) read
  simpa only [mulVec_mulVec,← mul_assoc,UT,one_mul,one_mulVec] using mapped

end SymPlGH
