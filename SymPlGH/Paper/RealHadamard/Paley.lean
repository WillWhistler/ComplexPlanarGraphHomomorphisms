module

public import SymPlGH.Paper.RealHadamard.PaleyMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Paley matrix of order twelve on one face: the transfer matrix

Write `H` for the Paley matrix of order twelve, `D_L(i) = H(i,1)` and `D_R(j) = H(1,j)`. The
pinned path gadget of the appendix on real Hadamard cores has, up to known nonzero factors,
transfer matrix `A^m` between its two bare marks, where

  `A = D_L H D_R Hᵀ / 12`.

Here:
* `T_ijk = ∑_r H_ir H_jr H_kr` is `±4` at three distinct finite indices;
* the entries of `N = H D_R Hᵀ` are `N_ij = T_{i1j}`: in the rows and columns of the indices
  `0, 1` only the two mutual entries `N_01 = N_10 = 12` are nonzero; on the ten other indices
  the diagonal vanishes and every off-diagonal square is `16`;
* `A` is a real orthogonal matrix with `Tr(A²) = -28/9`;
* no two distinct powers of `A` are proportional. A finite-order rational matrix has integer
  trace (its eigenvalues are roots of unity, hence algebraic integers), so `A²` has infinite
  order, while proportional powers of the orthogonal `A` would give a power equal to `±1`.
-/

namespace SymPlGH.Paper.RealHadamard

open Matrix

section FiniteOrderTrace

/-- **A rational matrix of finite order has integer trace.** If `B ^ k = 1` with `k > 0`, the
eigenvalues of `B` in `ℂ` are `k`-th roots of unity, hence integral over `ℤ`; their sum, the
trace, is then a rational algebraic integer, hence an integer. -/
theorem exists_int_trace_of_pow_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℚ) {k : ℕ} (hk : 0 < k) (hB : B ^ k = 1) : ∃ z : ℤ, B.trace = z := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, by simp [Matrix.trace]⟩
  set Bc : Matrix n n ℂ := B.map (algebraMap ℚ ℂ) with hBc
  have hBck : Bc ^ k = 1 := by
    rw [hBc, ← RingHom.mapMatrix_apply, ← map_pow, hB, map_one]
  have hroot : ∀ μ ∈ Bc.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hsp : μ ∈ spectrum ℂ Bc :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hμ)
    have h1 : μ ^ k ∈ spectrum ℂ (Bc ^ k) := spectrum.pow_mem_pow Bc k hsp
    rw [hBck, spectrum.one_eq] at h1
    have hμk : μ ^ k = 1 := h1
    refine ⟨Polynomial.X ^ k - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk.ne', ?_⟩
    simp [hμk]
  have htr : IsIntegral ℤ (algebraMap ℚ ℂ B.trace) := by
    rw [AddMonoidHom.map_trace (algebraMap ℚ ℂ) B, ← hBc, Matrix.trace_eq_sum_roots_charpoly]
    exact IsIntegral.multiset_sum hroot
  have hq : IsIntegral ℤ B.trace :=
    (isIntegral_algHom_iff (algebraMap ℚ ℂ).toIntAlgHom (algebraMap ℚ ℂ).injective).1 htr
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz, eq_intCast]⟩

end FiniteOrderTrace

section Triples

/-- The triple sums `T_ijk = ∑_r H_ir H_jr H_kr` of the Paley matrix. -/
def paleyTriple (i j k : Fin 12) : ℤ := ∑ r, paley i r * paley j r * paley k r

/-- **`T_ijk = ±4`** at three distinct finite indices. -/
theorem paleyTriple_eq_four_or (i j k : Fin 12) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    paleyTriple i j k = 4 ∨ paleyTriple i j k = -4 := by
  revert i j k
  decide

end Triples

section Transfer

/-- The left signs `D_L(i) = H(i,1)`. -/
def paleyLeftSign (i : Fin 12) : ℤ := paley i 1

/-- The right signs `D_R(j) = H(1,j)`. -/
def paleyRightSign (j : Fin 12) : ℤ := paley 1 j

/-- The integer matrix `N = H D_R Hᵀ`. -/
def paleyMiddle : Matrix (Fin 12) (Fin 12) ℤ :=
  paley * diagonal paleyRightSign * paley.transpose

theorem paleyMiddle_apply (i j : Fin 12) : paleyMiddle i j = paleyTriple i 1 j := by
  rw [paleyMiddle, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, paleyTriple, paleyRightSign]

/-- The rows and columns of the indices `0` and `1` of `N`: only `N_01 = N_10 = 12` is
nonzero there. -/
theorem paleyMiddle_low (i : Fin 12) :
    paleyMiddle 0 i = (if i = 1 then 12 else 0) ∧ paleyMiddle i 0 = (if i = 1 then 12 else 0) ∧
      paleyMiddle 1 i = (if i = 0 then 12 else 0) ∧
        paleyMiddle i 1 = (if i = 0 then 12 else 0) := by
  simp only [paleyMiddle_apply]
  revert i
  decide

/-- On the ten indices other than `0, 1` the diagonal of `N` vanishes and every
off-diagonal entry of `N` has square `16`. -/
theorem paleyMiddle_high (i j : Fin 12) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hj0 : j ≠ 0)
    (hj1 : j ≠ 1) : paleyMiddle i j ^ 2 = if i = j then 0 else 16 := by
  simp only [paleyMiddle_apply]
  revert i j
  decide

/-- The two signs `D_L(0), D_L(1)` are opposite and the ten others sum to zero. -/
theorem paleyLeftSign_sums : paleyLeftSign 0 = - paleyLeftSign 1 ∧
    ∑ i ∈ (Finset.univ.filter fun i : Fin 12 => i ≠ 0 ∧ i ≠ 1), paleyLeftSign i = 0 := by
  decide

/-- The integer matrix `12 A = D_L H D_R Hᵀ`. -/
def paleyTransferInt : Matrix (Fin 12) (Fin 12) ℤ := diagonal paleyLeftSign * paleyMiddle

/-- **The transfer matrix** `A = D_L H D_R Hᵀ / 12` of the pinned path gadget. -/
def paleyTransfer : Matrix (Fin 12) (Fin 12) ℚ :=
  (1 / 12 : ℚ) • paleyTransferInt.map (Int.castRingHom ℚ)

theorem paley_transpose_mul :
    paley.transpose * paley = (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  revert i j
  decide

theorem diagonal_sign_mul_self {s : Fin 12 → ℤ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    diagonal s * diagonal s = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases hs i with h | h <;> simp [h]

theorem paleyRightSign_sq : diagonal paleyRightSign * diagonal paleyRightSign = 1 :=
  diagonal_sign_mul_self fun j => paley_entry 1 j

theorem paleyLeftSign_sq : diagonal paleyLeftSign * diagonal paleyLeftSign = 1 :=
  diagonal_sign_mul_self fun i => paley_entry i 1

/-- `N Nᵀ = 144`. -/
theorem paleyMiddle_mul_transpose :
    paleyMiddle * paleyMiddle.transpose = (144 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  have hT : paleyMiddle.transpose = paley * diagonal paleyRightSign * paley.transpose := by
    simp only [paleyMiddle, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hT]
  calc paleyMiddle * (paley * diagonal paleyRightSign * paley.transpose)
      = paley * diagonal paleyRightSign * (paley.transpose * paley) * diagonal paleyRightSign *
          paley.transpose := by simp only [paleyMiddle, Matrix.mul_assoc]
    _ = (12 : ℤ) • (paley * (diagonal paleyRightSign * diagonal paleyRightSign) *
          paley.transpose) := by
        rw [paley_transpose_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (144 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
        rw [paleyRightSign_sq, Matrix.mul_one, paley_mul_transpose, smul_smul]
        norm_num

theorem paleyTransferInt_mul_transpose :
    paleyTransferInt * paleyTransferInt.transpose =
      (144 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  calc paleyTransferInt * paleyTransferInt.transpose
      = diagonal paleyLeftSign * (paleyMiddle * paleyMiddle.transpose) *
          diagonal paleyLeftSign := by
        simp only [paleyTransferInt, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = (144 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
        rw [paleyMiddle_mul_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          paleyLeftSign_sq]

/-- **`A` is orthogonal**: `A Aᵀ = 1`. -/
theorem paleyTransfer_mul_transpose : paleyTransfer * paleyTransfer.transpose = 1 := by
  have h : paleyTransferInt.map (Int.castRingHom ℚ) *
      (paleyTransferInt.map (Int.castRingHom ℚ)).transpose = (144 : ℚ) • 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, paleyTransferInt_mul_transpose]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  rw [paleyTransfer, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    smul_smul]
  norm_num

theorem paleyTransfer_transpose_mul : paleyTransfer.transpose * paleyTransfer = 1 :=
  mul_eq_one_comm.1 paleyTransfer_mul_transpose

theorem paleyTransferInt_trace_sq : (paleyTransferInt * paleyTransferInt).trace = -448 := by
  decide

/-- **`Tr(A²) = -28/9`.** -/
theorem paleyTransfer_trace_sq : (paleyTransfer ^ 2).trace = -28 / 9 := by
  rw [pow_two, paleyTransfer, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    ← Matrix.map_mul, ← AddMonoidHom.map_trace, paleyTransferInt_trace_sq]
  norm_num

end Transfer

section Powers

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_mul_transpose_pow {A : Matrix n n ℚ} (hA : A * A.transpose = 1) (k : ℕ) :
    A ^ k * (A ^ k).transpose = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA,
      Matrix.one_mul, ih]

/-- Two proportional distinct powers of an orthogonal matrix give a positive power equal to a
scalar. -/
theorem exists_pow_eq_smul_one {A : Matrix n n ℚ} [Nonempty n] (hA : A * A.transpose = 1)
    {m m' : ℕ} (hmm : m ≠ m') {c : ℚ} (h : A ^ m = c • A ^ m') :
    ∃ (k : ℕ) (d : ℚ), 0 < k ∧ A ^ k = d • (1 : Matrix n n ℚ) := by
  have hA' : A.transpose * A = 1 := mul_eq_one_comm.1 hA
  rcases lt_or_gt_of_ne hmm with hlt | hlt
  · -- `A ^ m = c • A ^ m * A ^ (m' - m)`
    refine ⟨m' - m, c⁻¹, by omega, ?_⟩
    have hm' : A ^ m' = A ^ m * A ^ (m' - m) := by rw [← pow_add]; congr 1; omega
    have hL : (A ^ m).transpose * A ^ m = 1 :=
      mul_eq_one_comm.1 (pow_mul_transpose_pow hA m)
    have h1 : (1 : Matrix n n ℚ) = c • A ^ (m' - m) := by
      have := congrArg (fun M => (A ^ m).transpose * M) h
      simp only [hm', Matrix.mul_smul, ← Matrix.mul_assoc, hL, Matrix.one_mul] at this
      exact this
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h1
      exact one_ne_zero h1
    rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · refine ⟨m - m', c, by omega, ?_⟩
    have hm : A ^ m = A ^ (m - m') * A ^ m' := by rw [← pow_add]; congr 1; omega
    have hR := pow_mul_transpose_pow hA m'
    have := congrArg (fun M => M * (A ^ m').transpose) h
    simp only [hm, Matrix.smul_mul, Matrix.mul_assoc, hR, Matrix.mul_one] at this
    exact this

/-- A positive power of an orthogonal matrix equal to a scalar has square equal to one. -/
theorem pow_two_mul_eq_one {A : Matrix n n ℚ} [Nonempty n] (hA : A * A.transpose = 1) {k : ℕ}
    {d : ℚ} (h : A ^ k = d • (1 : Matrix n n ℚ)) : A ^ (2 * k) = 1 := by
  have h1 := pow_mul_transpose_pow hA k
  rw [h, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul] at h1
  rw [mul_comm, pow_mul, h, pow_two, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    h1]

end Powers

/-- **No two powers of `A` are proportional.** For the transfer matrix
`A = D_L H D_R Hᵀ / 12` of the Paley matrix of order twelve and distinct `m, m'`, `A ^ m` is not
a rational multiple of `A ^ m'`. Otherwise some positive power of `A²` would be the identity,
and `Tr(A²) = -28/9` would be an integer. -/
theorem paleyTransfer_pow_ne_smul_pow {m m' : ℕ} (hmm : m ≠ m') (c : ℚ) :
    paleyTransfer ^ m ≠ c • paleyTransfer ^ m' := by
  intro h
  obtain ⟨k, d, hk, hd⟩ := exists_pow_eq_smul_one paleyTransfer_mul_transpose hmm h
  have h2 := pow_two_mul_eq_one paleyTransfer_mul_transpose hd
  rw [pow_mul] at h2
  obtain ⟨z, hz⟩ := exists_int_trace_of_pow_eq_one (paleyTransfer ^ 2) hk h2
  rw [paleyTransfer_trace_sq] at hz
  have h9 : (9 * z : ℚ) = -28 := by rw [← hz]; norm_num
  have h9' : 9 * z = -28 := by exact_mod_cast h9
  omega

end SymPlGH.Paper.RealHadamard
