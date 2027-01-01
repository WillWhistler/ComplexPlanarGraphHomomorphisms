module

public import SymPlGH.Paper.Section15FrobeniusTraceForm
public import SymPlGH.Paper.Section15NativeCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The standard form of a braided commutative special dagger Frobenius algebra (Lemma 15.17(b))

Let `(N, m, η)` be a special dagger Frobenius algebra of matrices with a passage `σ` of `N` through itself
that is self-adjoint, its own inverse, natural for the coproduct and the unit, and for which the product is
commutative, `m σ = m`. Write `C` for the matrix of the cup `mᴴ η`, `Q = C Cᴴ` and `R = Cᵀ C̄`.

* `eq_of_ratio_sum_eq_card`: for a doubly stochastic array `S` and positive weights `d`,
  `∑ S i j d i / d j ≥ card`, with equality only if `d i = d j` wherever `S i j ≠ 0`;
* `comm_of_trace_eq_card`: hence for a unitary `U` and `A = K Kᴴ` with inverse `B`,
  `tr (U B Uᴴ A) = card` forces `U A = A U`;
* `cupMat_snake`: the snake identity `C̄ C = 1`;
* `self_cupGram_natural`: **the passage commutes with the Gram matrix of the cup**, `σ (Q ⊗ 1) = (1 ⊗ Q) σ`:
  the cup passes the carrier along both legs, and the entries of the passage are matrices on the finite
  carrier, so the trace bound applies;
* `flip_cup_eq_cup`: the cup is symmetric for the plain flip, since `σ τ` is unitary, commutes with
  `1 ⊗ R` and moves the cup by `1 ⊗ R` with `R` positive;
* `std_of_braided`: **the standard form** `ηᴴ a = tr L_a`;
* `FineCut.z_std`: the standard form of the centre of the native vacuum of a fine cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

/-! ### A trace bound for unitary conjugation -/

/-- **A weighted ratio sum over a doubly stochastic array is at least the number of indices**, with equality
only if the weights agree wherever the array does not vanish. -/
theorem eq_of_ratio_sum_eq_card {ι : Type*} [Fintype ι] (S : ι → ι → ℝ) (d : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, ∑ j, S i j = 1) (hcol : ∀ j, ∑ i, S i j = 1)
    (hd : ∀ i, 0 < d i) (h : ∑ i, ∑ j, S i j * (d i / d j) = Fintype.card ι) :
    ∀ i j, S i j ≠ 0 → d i = d j := by
  have hlog : ∑ i, ∑ j, S i j * Real.log (d i / d j) = 0 := by
    have e : ∀ i j, S i j * Real.log (d i / d j) = S i j * Real.log (d i) - S i j * Real.log (d j) := by
      intro i j
      rw [Real.log_div (hd i).ne' (hd j).ne']
      ring
    simp only [e, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => S i j * Real.log (d j))]
    simp only [← Finset.sum_mul, hrow, hcol, one_mul, sub_self]
  have hsum : ∑ i, ∑ j, S i j = Fintype.card ι := by simp [hrow]
  have hf : ∀ i j, 0 ≤ S i j * (d i / d j - 1 - Real.log (d i / d j)) := fun i j =>
    mul_nonneg (hS i j) (by linarith [Real.log_le_sub_one_of_pos (div_pos (hd i) (hd j))])
  have htot : ∑ i, ∑ j, S i j * (d i / d j - 1 - Real.log (d i / d j)) = 0 := by
    have e : ∀ i j, S i j * (d i / d j - 1 - Real.log (d i / d j)) =
        S i j * (d i / d j) - S i j - S i j * Real.log (d i / d j) := by
      intro i j
      ring
    simp only [e, Finset.sum_sub_distrib]
    rw [h, hsum, hlog]
    ring
  intro i j hij
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hf i j)).mp htot i
    (Finset.mem_univ _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf i j)).mp h1 j (Finset.mem_univ _)
  have hx : d i / d j - 1 - Real.log (d i / d j) = 0 := (mul_eq_zero.mp hzero).resolve_left hij
  by_contra hne
  have hq : d i / d j ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq (hd j).ne').mp h1)
  have := Real.log_lt_sub_one_of_pos (div_pos (hd i) (hd j)) hq
  linarith

theorem vec_conjTranspose_mul_self {ι : Type*} [Fintype ι] (u : Matrix ι Unit ℂ) :
    (uᴴ * u) () () = ((∑ i, Complex.normSq (u i ()) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- **A unitary whose conjugation of a positive matrix keeps the trace pairing with its inverse at the
dimension commutes with it.** -/
theorem comm_of_trace_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (U A B K : Matrix ι ι ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hA : A = K * Kᴴ) (hAB : A * B = 1)
    (htr : (U * B * Uᴴ * A).trace = Fintype.card ι) : U * A = A * U := by
  have hAh : A.IsHermitian := hA ▸ Matrix.isHermitian_mul_conjTranspose_self K
  set W : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have hW1 : Wᴴ * W = 1 := by
    have := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
    rw [hW, ← Matrix.star_eq_conjTranspose]
    exact this
  have hW2 : W * Wᴴ = 1 := by
    have := Unitary.coe_mul_star_self hAh.eigenvectorUnitary
    rw [Unitary.coe_star] at this
    rw [hW, ← Matrix.star_eq_conjTranspose]
    exact this
  set D : Matrix ι ι ℂ := Wᴴ * A * W with hDdef
  have hDdiag : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    have h := hAh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, ← hW] at h
    rw [hDdef, h, Matrix.diagonal_apply_ne _ hij]
  set E : Matrix ι ι ℂ := Wᴴ * K with hE
  have hDE : D = E * Eᴴ := by
    rw [hDdef, hE, hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hDii : ∀ i, D i i = ((∑ k, Complex.normSq (E i k) : ℝ) : ℂ) := by
    intro i
    rw [hDE, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  set B' : Matrix ι ι ℂ := Wᴴ * B * W with hB'
  have hDB : D * B' = 1 := by
    rw [hDdef, hB']
    calc Wᴴ * A * W * (Wᴴ * B * W) = Wᴴ * A * (W * Wᴴ) * B * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW2, Matrix.mul_one, Matrix.mul_assoc Wᴴ A B, hAB, Matrix.mul_one, hW1]
  have hDB_apply : ∀ i j, D i i * B' i j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hDB i) j
    rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rw [hDdiag i k (Ne.symm hk), zero_mul],
      Matrix.one_apply] at h
    exact h
  have hDne : ∀ i, D i i ≠ 0 := fun i h => by
    have := hDB_apply i i
    rw [h, zero_mul, ite_eq_left rfl] at this
    exact zero_ne_one this
  set e : ι → ℝ := fun i => ∑ k, Complex.normSq (E i k) with he
  have hepos : ∀ i, 0 < e i := by
    intro i
    have h0 : 0 ≤ e i := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hDne i
      rw [hDii i]
      exact_mod_cast h.symm
  have hDe : ∀ i, D i i = (e i : ℂ) := hDii
  have hB'_apply : ∀ i j, B' i j = if i = j then ((e i : ℂ))⁻¹ else 0 := by
    intro i j
    have h := hDB_apply i j
    rw [hDe i] at h
    have hne : (e i : ℂ) ≠ 0 := by exact_mod_cast (hepos i).ne'
    split_ifs with hij
    · rw [ite_eq_left hij] at h
      exact eq_inv_of_mul_eq_one_right h
    · rw [ite_eq_right hij] at h
      exact (mul_eq_zero.mp h).resolve_left hne
  set U' : Matrix ι ι ℂ := Wᴴ * U * W with hU'
  have hU'1 : U'ᴴ * U' = 1 := by
    rw [hU', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * (Uᴴ * W) * (Wᴴ * U * W) = Wᴴ * Uᴴ * (W * Wᴴ) * U * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW2, Matrix.mul_one, Matrix.mul_assoc Wᴴ Uᴴ U, hU1, Matrix.mul_one, hW1]
  have hU'2 : U' * U'ᴴ = 1 := by
    rw [hU', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * U * W * (Wᴴ * (Uᴴ * W)) = Wᴴ * U * (W * Wᴴ) * Uᴴ * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW2, Matrix.mul_one, Matrix.mul_assoc Wᴴ U Uᴴ, hU2, Matrix.mul_one, hW1]
  -- the trace in the eigenbasis
  have hconj : U' * B' * U'ᴴ * D = Wᴴ * (U * B * Uᴴ * A) * W := by
    rw [hU', hB', hDdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * U * W * (Wᴴ * B * W) * (Wᴴ * (Uᴴ * W)) * (Wᴴ * A * W)
        = Wᴴ * U * (W * Wᴴ) * B * (W * Wᴴ) * Uᴴ * (W * Wᴴ) * A * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (U * B * Uᴴ * A) * W := by rw [hW2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr' : (U' * B' * U'ᴴ * D).trace = Fintype.card ι := by
    rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW2, Matrix.one_mul, htr]
  have hentry : (U' * B' * U'ᴴ * D).trace =
      ((∑ i, ∑ j, Complex.normSq (U' i j) * (e i / e j) : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rw [hDdiag k i hk, mul_zero], hDe i]
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_eq_single j fun k hk => by rw [hB'_apply k j, ite_eq_right hk, mul_zero],
      hB'_apply j j, ite_eq_left rfl, Matrix.conjTranspose_apply]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, div_eq_mul_inv]
    simp only [Complex.star_def]
    ring
  have hreal : ∑ i, ∑ j, Complex.normSq (U' i j) * (e i / e j) = Fintype.card ι := by
    have h := htr'.symm.trans hentry
    exact_mod_cast h.symm
  have hrow : ∀ i, ∑ j, Complex.normSq (U' i j) = 1 := by
    intro i
    have h := congrFun (congrFun hU'2 i) i
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left rfl] at h
    have h' : ((∑ j, Complex.normSq (U' i j) : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    exact_mod_cast h'
  have hcol : ∀ j, ∑ i, Complex.normSq (U' i j) = 1 := by
    intro j
    have h := congrFun (congrFun hU'1 j) j
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left rfl] at h
    have h' : ((∑ i, Complex.normSq (U' i j) : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
      rfl
    exact_mod_cast h'
  have heq := eq_of_ratio_sum_eq_card (fun i j => Complex.normSq (U' i j)) e
    (fun i j => Complex.normSq_nonneg _) hrow hcol hepos hreal
  have hcomm' : U' * D = D * U' := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single j fun k hk => by rw [hDdiag k j hk, mul_zero],
      Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rw [hDdiag i k (Ne.symm hk), zero_mul],
      hDe i, hDe j]
    by_cases h0 : U' i j = 0
    · rw [h0, zero_mul, mul_zero]
    · have := heq i j (fun h => h0 (Complex.normSq_eq_zero.mp h))
      rw [this, mul_comm]
  -- back to the original frame
  have hUW : U = W * U' * Wᴴ := by
    rw [hU']
    calc U = (W * Wᴴ) * U * (W * Wᴴ) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * U * W) * Wᴴ := by simp only [Matrix.mul_assoc]
  have hAW : A = W * D * Wᴴ := by
    rw [hDdef]
    calc A = (W * Wᴴ) * A * (W * Wᴴ) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * A * W) * Wᴴ := by simp only [Matrix.mul_assoc]
  calc U * A = W * U' * (Wᴴ * W) * D * Wᴴ := by
        rw [hUW, hAW]; simp only [Matrix.mul_assoc]
    _ = W * (U' * D) * Wᴴ := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = W * D * (Wᴴ * W) * U' * Wᴴ := by rw [hcomm', hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A * U := by rw [hUW, hAW]; simp only [Matrix.mul_assoc]

/-! ### The cup matrix and the plain flip -/

section CupMatrix

variable {N : Type} [Fintype N] [DecidableEq N] {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ}

/-- The cup `mᴴ η` as a square matrix. -/
def cupMat (m : Matrix N (N × N) ℂ) (η : Matrix N Unit ℂ) : Matrix N N ℂ :=
  Matrix.of fun i j => algCup m η (i, j) ()

/-- The inverse of the Gram matrix of the cup, `Cᵀ C̄`. -/
def cupR (m : Matrix N (N × N) ℂ) (η : Matrix N Unit ℂ) : Matrix N N ℂ :=
  (cupMat m η)ᵀ * (cupMat m η).map star

/-- The Gram matrix of the cup, `C Cᴴ`. -/
def cupQ (m : Matrix N (N × N) ℂ) (η : Matrix N Unit ℂ) : Matrix N N ℂ :=
  cupMat m η * (cupMat m η)ᴴ

theorem cupMat_apply (i j : N) : cupMat m η i j = ∑ t, star (m t (i, j)) * η t () := by
  simp [cupMat, algCup, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem map_star_conjTranspose (A : Matrix N N ℂ) : (A.map star)ᴴ = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem map_star_transpose (A : Matrix N N ℂ) : (A.map star)ᵀ = Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem transpose_conjTranspose' (A : Matrix N N ℂ) : (Aᵀ)ᴴ = A.map star := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem coordFlip_mul_apply {κ : Type*} (Y : Matrix (N × N) κ ℂ) (p : N × N) (k : κ) :
    (coordFlip N * Y) p k = Y p.swap k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single p.swap fun q hq => by
    simp only [coordFlip, Matrix.of_apply]
    rw [ite_eq_right (fun h => hq (by rw [h, Prod.swap_swap])), zero_mul]]
  simp [coordFlip]

theorem mul_coordFlip_apply (Y : Matrix (N × N) (N × N) ℂ) (p q : N × N) :
    (Y * coordFlip N) p q = Y p q.swap := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single q.swap fun r hr => by
    simp only [coordFlip, Matrix.of_apply]
    rw [ite_eq_right hr, mul_zero]]
  simp [coordFlip]

theorem coordFlip_mul_self : coordFlip N * coordFlip N = 1 := by
  ext p q
  rw [coordFlip_mul_apply]
  simp only [coordFlip, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← Prod.swap_swap p, h', Prod.swap_swap]))]

theorem coordFlip_conjTranspose : (coordFlip N)ᴴ = coordFlip N := by
  ext p q
  simp only [Matrix.conjTranspose_apply, coordFlip, Matrix.of_apply]
  by_cases h : p = q.swap
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Prod.swap_swap])]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', Prod.swap_swap]))]; simp

theorem coordFlip_kronecker (A : Matrix N N ℂ) :
    coordFlip N * ((1 : Matrix N N ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix N N ℂ)) * coordFlip N := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [coordFlip_mul_apply, mul_coordFlip_apply]
  simp only [Matrix.kroneckerMap_apply, Prod.swap_prod_mk]
  ring

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

/-- **The snake identity** `C̄ C = 1` for the cup matrix. -/
theorem cupMat_snake : (cupMat m η).map star * cupMat m η = 1 := by
  ext a j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.map_apply, cupMat_apply, star_sum, star_mul', star_star]
  have step1 : ∑ b, (∑ r, m r (a, b) * star (η r ())) * (∑ t, star (m t (b, j)) * η t ()) =
      ∑ r, ∑ t, star (η r ()) * η t () * ∑ b, m r (a, b) * star (m t (b, j)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [sum_cyc3, sum_cyc3, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by
      ring
  have step2 : ∀ r t, ∑ b, m r (a, b) * star (m t (b, j)) = ∑ s, star (m s (r, j)) * m s (a, t) :=
    fun r t => (frobenius_apply laws r j a t).symm
  rw [step1]
  simp only [step2, Finset.mul_sum]
  rw [sum_cyc3]
  have step3 : ∀ s, ∑ r, ∑ t, star (η r ()) * η t () * (star (m s (r, j)) * m s (a, t)) =
      star (∑ r, m s (r, j) * η r ()) * ∑ t, m s (a, t) * η t () := by
    intro s
    rw [star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by rw [star_mul']; ring
  simp only [step3, unit_left_apply laws, unit_right_apply laws, star_ite_zero, star_one]
  by_cases h : a = j
  · subst h; simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun s _ => by
      by_cases hs : s = a
      · subst hs; rw [ite_eq_right h, zero_mul]
      · rw [ite_eq_right hs, mul_zero]

theorem cupMat_mul_map_star : cupMat m η * (cupMat m η).map star = 1 :=
  mul_eq_one_comm.mp (cupMat_snake laws)

/-- The Gram matrix of the cup and `Cᵀ C̄` are inverse. -/
theorem cupQ_mul_cupR : cupQ m η * cupR m η = 1 := by
  have h : (cupMat m η)ᴴ * (cupMat m η)ᵀ = 1 := by
    rw [← map_star_transpose, ← Matrix.transpose_mul, cupMat_mul_map_star laws, Matrix.transpose_one]
  unfold cupQ cupR
  calc cupMat m η * (cupMat m η)ᴴ * ((cupMat m η)ᵀ * (cupMat m η).map star)
      = cupMat m η * ((cupMat m η)ᴴ * (cupMat m η)ᵀ) * (cupMat m η).map star := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, cupMat_mul_map_star laws]

theorem cupR_mul_cupQ : cupR m η * cupQ m η = 1 := mul_eq_one_comm.mp (cupQ_mul_cupR laws)

omit laws in
theorem cupR_herm : (cupR m η)ᴴ = cupR m η := by
  unfold cupR
  rw [Matrix.conjTranspose_mul, map_star_conjTranspose, transpose_conjTranspose']

omit laws in
theorem cupQ_herm : (cupQ m η)ᴴ = cupQ m η := by
  unfold cupQ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **The plain flip moves the cup by `Cᵀ C̄` on the first leg.** -/
theorem coordFlip_cup : coordFlip N * algCup m η = (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * algCup m η := by
  have hRC : cupR m η * cupMat m η = (cupMat m η)ᵀ := by
    unfold cupR
    rw [Matrix.mul_assoc, cupMat_snake laws, Matrix.mul_one]
  ext ⟨i, j⟩ u
  obtain rfl : u = () := rfl
  rw [coordFlip_mul_apply]
  have h := congrFun (congrFun hRC i) j
  rw [Matrix.transpose_apply, Matrix.mul_apply] at h
  simp only [Prod.swap_prod_mk]
  change cupMat m η j i = _
  rw [← h, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right (Ne.symm hl), mul_zero, zero_mul]]
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left rfl, mul_one]
  rfl

end CupMatrix

/-! ### The passage commutes with the Gram matrix of the cup -/

section Gram

variable {N : Type} [Fintype N] [DecidableEq N] {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ}
  {σ : Matrix (N × N) (N × N) ℂ}

/-- The passage with its output legs exchanged: cable first, carrier second. -/
def swapRows (σ : Matrix (N × N) (N × N) ℂ) : Matrix (N × N) (N × N) ℂ := Matrix.of fun p q => σ p.swap q

/-- The passage with its output cable and input cable exchanged. -/
def crossMat (σ : Matrix (N × N) (N × N) ℂ) : Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun p q => σ (p.2, q.1) (p.1, q.2)

theorem swapRows_mul (Y : Matrix (N × N) (N × N) ℂ) : swapRows σ * Y = swapRows (σ * Y) := by
  ext p q
  simp [swapRows, Matrix.mul_apply]

theorem kronecker_one_mul_swapRows (A : Matrix N N ℂ) :
    (A ⊗ₖ (1 : Matrix N N ℂ)) * swapRows σ = swapRows (((1 : Matrix N N ℂ) ⊗ₖ A) * σ) := by
  ext ⟨u, y⟩ q
  simp only [swapRows, Matrix.of_apply, Matrix.mul_apply, Prod.swap_prod_mk]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  all_goals exact Finset.sum_congr rfl fun w _ => by simp [Prod.swap_prod_mk]

theorem swapRows_injective {A B : Matrix (N × N) (N × N) ℂ} (h : swapRows A = swapRows B) : A = B := by
  ext p q
  have := congrFun (congrFun h p.swap) q
  simpa [swapRows] using this

theorem swapRows_unitary (hu : σᴴ * σ = 1) (hu' : σ * σᴴ = 1) :
    (swapRows σ)ᴴ * swapRows σ = 1 ∧ swapRows σ * (swapRows σ)ᴴ = 1 := by
  constructor
  · rw [← hu]
    ext q q'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapRows, Matrix.of_apply]
    exact Fintype.sum_equiv (Equiv.prodComm N N) _ _ fun p => rfl
  · ext p p'
    have h := congrFun (congrFun hu' p.swap) p'.swap
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.swap_inj] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapRows, Matrix.of_apply, Matrix.one_apply]
    exact h

/-- The trace of `Xᴴ X` is the sum of the squared moduli of the entries. -/
theorem trace_conjTranspose_mul_self_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix ι κ ℂ) :
    (Yᴴ * Y).trace = ∑ p : ι × κ, star (Y p.1 p.2) * Y p.1 p.2 := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem crossMat_trace : ((crossMat σ)ᴴ * crossMat σ).trace = (σᴴ * σ).trace := by
  rw [trace_conjTranspose_mul_self_eq, trace_conjTranspose_mul_self_eq]
  let e : (N × N) × (N × N) ≃ (N × N) × (N × N) :=
    { toFun := fun p => ((p.1.2, p.2.1), (p.1.1, p.2.2))
      invFun := fun p => ((p.2.1, p.1.1), (p.1.2, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun p => rfl

/-- **The cup passes the carrier**, in the exchanged coordinates: `σ' (C ⊗ 1) σ× = C ⊗ 1`. -/
theorem swapRows_cup_crossMat (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    swapRows σ * (cupMat m η ⊗ₖ (1 : Matrix N N ℂ)) * crossMat σ = cupMat m η ⊗ₖ (1 : Matrix N N ℂ) := by
  ext ⟨u, y₀⟩ ⟨s, y⟩
  have h := cup_passes_apply natMul natUnit y₀ u s y
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [cupMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [← h]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapRows, crossMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.swap_prod_mk, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [sum_cyc3]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

/-- **The passage commutes with the Gram matrix of the cup**: `σ (Q ⊗ 1) = (1 ⊗ Q) σ`. -/
theorem self_cupGram_natural (hσh : σᴴ = σ) (hσ : σ * σ = 1)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    σ * (cupQ m η ⊗ₖ (1 : Matrix N N ℂ)) = ((1 : Matrix N N ℂ) ⊗ₖ cupQ m η) * σ := by
  set C := cupMat m η with hC
  set Cb := C.map star with hCb
  set B := swapRows σ with hB
  have hu : σᴴ * σ = 1 := by rw [hσh, hσ]
  have hu' : σ * σᴴ = 1 := by rw [hσh, hσ]
  obtain ⟨hB1, hB2⟩ := swapRows_unitary hu hu'
  have hN1 := swapRows_cup_crossMat (m := m) (η := η) natMul natUnit
  rw [← hC, ← hB] at hN1
  have hsnake : Cb * C = 1 := cupMat_snake laws
  have h1 : (Cb ⊗ₖ (1 : Matrix N N ℂ)) * (C ⊗ₖ (1 : Matrix N N ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hsnake, Matrix.mul_one, Matrix.one_kronecker_one]
  -- the exchanged passage in terms of the passage
  have hG : crossMat σ = (Cb ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (C ⊗ₖ (1 : Matrix N N ℂ)) := by
    calc crossMat σ = (Cb ⊗ₖ (1 : Matrix N N ℂ)) * (C ⊗ₖ (1 : Matrix N N ℂ)) * crossMat σ := by
          rw [h1, Matrix.one_mul]
      _ = (Cb ⊗ₖ (1 : Matrix N N ℂ)) * (Bᴴ * B) * (C ⊗ₖ (1 : Matrix N N ℂ)) * crossMat σ := by
          rw [hB1, Matrix.mul_one]
      _ = (Cb ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (B * (C ⊗ₖ (1 : Matrix N N ℂ)) * crossMat σ) := by
          simp only [Matrix.mul_assoc]
      _ = (Cb ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (C ⊗ₖ (1 : Matrix N N ℂ)) := by rw [hN1]
  have hCbH : Cbᴴ = Cᵀ := map_star_conjTranspose C
  have htrG : ((crossMat σ)ᴴ * crossMat σ).trace = Fintype.card (N × N) := by
    rw [crossMat_trace, hu, Matrix.trace_one]
  have hR1 : cupR m η ⊗ₖ (1 : Matrix N N ℂ) = (Cᵀ ⊗ₖ (1 : Matrix N N ℂ)) * (Cb ⊗ₖ (1 : Matrix N N ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rfl
  have hQ1 : cupQ m η ⊗ₖ (1 : Matrix N N ℂ) = (C ⊗ₖ (1 : Matrix N N ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix N N ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rfl
  have e1 : (crossMat σ)ᴴ * crossMat σ = (Cᴴ ⊗ₖ (1 : Matrix N N ℂ)) *
      (B * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ) * (C ⊗ₖ (1 : Matrix N N ℂ)) := by
    rw [hG, hR1]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, hCbH, Matrix.mul_assoc]
  have htr : (B * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (cupQ m η ⊗ₖ (1 : Matrix N N ℂ))).trace =
      Fintype.card (N × N) := by
    calc (B * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (cupQ m η ⊗ₖ (1 : Matrix N N ℂ))).trace
        = (B * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ * (C ⊗ₖ (1 : Matrix N N ℂ)) *
            (Cᴴ ⊗ₖ (1 : Matrix N N ℂ))).trace := by rw [hQ1]; simp only [Matrix.mul_assoc]
      _ = ((Cᴴ ⊗ₖ (1 : Matrix N N ℂ)) * (B * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) * Bᴴ) *
            (C ⊗ₖ (1 : Matrix N N ℂ))).trace := Matrix.trace_mul_cycle _ _ _
      _ = ((crossMat σ)ᴴ * crossMat σ).trace := by rw [e1]
      _ = Fintype.card (N × N) := htrG
  have hK : cupQ m η ⊗ₖ (1 : Matrix N N ℂ) = (C ⊗ₖ (1 : Matrix N N ℂ)) * (C ⊗ₖ (1 : Matrix N N ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact hQ1
  have hAB : (cupQ m η ⊗ₖ (1 : Matrix N N ℂ)) * (cupR m η ⊗ₖ (1 : Matrix N N ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, cupQ_mul_cupR laws, Matrix.mul_one, Matrix.one_kronecker_one]
  have hcomm := comm_of_trace_eq_card B (cupQ m η ⊗ₖ (1 : Matrix N N ℂ)) (cupR m η ⊗ₖ (1 : Matrix N N ℂ))
    (C ⊗ₖ (1 : Matrix N N ℂ)) hB1 hB2 hK hAB htr
  rw [hB, swapRows_mul, kronecker_one_mul_swapRows] at hcomm
  exact swapRows_injective hcomm

end Gram

/-! ### The standard form -/

section Standard

variable {N : Type} [Fintype N] [DecidableEq N] {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ}
  {σ : Matrix (N × N) (N × N) ℂ}

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

/-- **The cup is symmetric for the plain flip**: `τ (mᴴ η) = mᴴ η`. -/
theorem flip_cup_eq_cup (hσh : σᴴ = σ) (hσ : σ * σ = 1) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    coordFlip N * algCup m η = algCup m η := by
  set c := algCup m η with hc
  set R := cupR m η with hR
  set Q := cupQ m η with hQ
  set F := coordFlip N with hF
  set T : Matrix (N × N) (N × N) ℂ := (1 : Matrix N N ℂ) ⊗ₖ R with hT
  set Tq : Matrix (N × N) (N × N) ℂ := (1 : Matrix N N ℂ) ⊗ₖ Q with hTq
  have h_rq : R * Q = 1 := cupR_mul_cupQ laws
  have hQR : Q * R = 1 := cupQ_mul_cupR laws
  have hTTq : T * Tq = 1 := by rw [hT, hTq, ← Matrix.mul_kronecker_mul, h_rq, Matrix.mul_one, Matrix.one_kronecker_one]
  have hTqT : Tq * T = 1 := by rw [hT, hTq, ← Matrix.mul_kronecker_mul, hQR, Matrix.mul_one, Matrix.one_kronecker_one]
  have hTh : Tᴴ = T := by rw [hT, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR, cupR_herm]
  have hTqh : Tqᴴ = Tq := by
    rw [hTq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ, cupQ_herm]
  have hFF : F * F = 1 := coordFlip_mul_self
  have hFh : Fᴴ = F := coordFlip_conjTranspose
  have hFT : F * T = (R ⊗ₖ (1 : Matrix N N ℂ)) * F := coordFlip_kronecker R
  -- the cup is fixed by the passage
  have hσc : σ * c = c := by
    have h1 : σ * mᴴ = mᴴ := by
      have := congrArg Matrix.conjTranspose hcomm
      rwa [Matrix.conjTranspose_mul, hσh] at this
    rw [hc, algCup, ← Matrix.mul_assoc, h1]
  have hFc : F * c = (R ⊗ₖ (1 : Matrix N N ℂ)) * c := coordFlip_cup laws
  -- the passage commutes with the Gram matrix and its inverse
  have hQnat := self_cupGram_natural laws hσh hσ natMul natUnit
  rw [← hQ] at hQnat
  have hRnat : σ * (R ⊗ₖ (1 : Matrix N N ℂ)) = T * σ := by
    calc σ * (R ⊗ₖ (1 : Matrix N N ℂ)) = (T * Tq) * σ * (R ⊗ₖ (1 : Matrix N N ℂ)) := by rw [hTTq, Matrix.one_mul]
      _ = T * (σ * (Q ⊗ₖ (1 : Matrix N N ℂ))) * (R ⊗ₖ (1 : Matrix N N ℂ)) := by
          rw [Matrix.mul_assoc T Tq σ, hTq, ← hQnat]
      _ = T * σ * ((Q * R) ⊗ₖ ((1 : Matrix N N ℂ) * (1 : Matrix N N ℂ))) := by
          rw [Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
      _ = T * σ := by rw [hQR, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]
  have hσT : σ * T = (R ⊗ₖ (1 : Matrix N N ℂ)) * σ := by
    calc σ * T = σ * (T * σ) * σ := by rw [Matrix.mul_assoc σ (T * σ) σ, Matrix.mul_assoc T σ σ, hσ, Matrix.mul_one]
      _ = σ * (σ * (R ⊗ₖ (1 : Matrix N N ℂ))) * σ := by rw [← hRnat]
      _ = (R ⊗ₖ (1 : Matrix N N ℂ)) * σ := by rw [← Matrix.mul_assoc, hσ, Matrix.one_mul]
  -- the unitary `V = σ τ`
  set V := σ * F with hV
  have hVc : V * c = T * c := by
    rw [hV, Matrix.mul_assoc, hFc, ← Matrix.mul_assoc, hRnat, Matrix.mul_assoc, hσc]
  have hVT : V * T = T * V := by
    rw [hV, Matrix.mul_assoc, hFT, ← Matrix.mul_assoc, hRnat, Matrix.mul_assoc]
  have hVh : Vᴴ = F * σ := by rw [hV, Matrix.conjTranspose_mul, hFh, hσh]
  have h_vv : Vᴴ * V = 1 := by
    rw [hVh, hV]
    calc F * σ * (σ * F) = F * (σ * σ) * F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hσ, Matrix.mul_one, hFF]
  have hVV' : V * Vᴴ = 1 := by
    rw [hVh, hV]
    calc σ * F * (F * σ) = σ * (F * F) * σ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFF, Matrix.mul_one, hσ]
  have hVhT : Vᴴ * T = T * Vᴴ := by
    calc Vᴴ * T = Vᴴ * (T * V) * Vᴴ := by
          rw [Matrix.mul_assoc Vᴴ (T * V) Vᴴ, Matrix.mul_assoc T V Vᴴ, hVV', Matrix.mul_one]
      _ = Vᴴ * (V * T) * Vᴴ := by rw [← hVT]
      _ = T * Vᴴ := by rw [← Matrix.mul_assoc, h_vv, Matrix.one_mul]
  have hVhc : Vᴴ * c = Tq * c := by
    have h1 : c = T * (Vᴴ * c) := by
      calc c = Vᴴ * (V * c) := by rw [← Matrix.mul_assoc, h_vv, Matrix.one_mul]
        _ = T * (Vᴴ * c) := by rw [hVc, ← Matrix.mul_assoc, hVhT, Matrix.mul_assoc]
    calc Vᴴ * c = (Tq * T) * (Vᴴ * c) := by rw [hTqT, Matrix.one_mul]
      _ = Tq * c := by rw [Matrix.mul_assoc, ← h1]
  -- the two moved cups have the norm of the cup and pair to it
  have n1 : (T * c)ᴴ * (T * c) = cᴴ * c := by
    rw [← hVc, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h_vv, Matrix.one_mul]
  have n2 : (Tq * c)ᴴ * (Tq * c) = cᴴ * c := by
    rw [← hVhc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hVV', Matrix.one_mul]
  have n3 : (T * c)ᴴ * (Tq * c) = cᴴ * c := by
    rw [Matrix.conjTranspose_mul, hTh, Matrix.mul_assoc, ← Matrix.mul_assoc T, hTTq, Matrix.one_mul]
  have n4 : (Tq * c)ᴴ * (T * c) = cᴴ * c := by
    rw [Matrix.conjTranspose_mul, hTqh, Matrix.mul_assoc, ← Matrix.mul_assoc Tq, hTqT, Matrix.one_mul]
  have hw : T * c - Tq * c = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, n1, n2, n3, n4]
    abel
  have hTTc : T * (T * c) = c := by
    rw [sub_eq_zero.mp hw, ← Matrix.mul_assoc, hTTq, Matrix.one_mul]
  -- `T` is positive, so it fixes the cup
  set u := T * c - c with hu
  have hTu : T * u = -u := by
    rw [hu, Matrix.mul_sub, hTTc, neg_sub]
  set Cb := (cupMat m η).map star with hCb
  have hTpos : T = ((1 : Matrix N N ℂ) ⊗ₖ Cb)ᴴ * ((1 : Matrix N N ℂ) ⊗ₖ Cb) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hCb,
      map_star_conjTranspose, hT, hR]
    rfl
  have hsq : (((1 : Matrix N N ℂ) ⊗ₖ Cb) * u)ᴴ * (((1 : Matrix N N ℂ) ⊗ₖ Cb) * u) + uᴴ * u = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix N N ℂ) ⊗ₖ Cb)ᴴ, ← hTpos, hTu,
      Matrix.mul_neg, neg_add_cancel]
  have hu0 : u = 0 := by
    have h := congrFun (congrFun hsq ()) ()
    rw [Matrix.add_apply, vec_conjTranspose_mul_self, vec_conjTranspose_mul_self, Matrix.zero_apply,
      ← Complex.ofReal_add] at h
    have hr := Complex.ofReal_eq_zero.mp h
    have h1 : 0 ≤ ∑ i, Complex.normSq ((((1 : Matrix N N ℂ) ⊗ₖ Cb) * u) i ()) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h2 : 0 ≤ ∑ i, Complex.normSq (u i ()) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h3 : ∑ i, Complex.normSq (u i ()) = 0 := by linarith
    rw [← Matrix.conjTranspose_mul_self_eq_zero]
    ext a b
    obtain rfl : a = () := rfl
    obtain rfl : b = () := rfl
    rw [vec_conjTranspose_mul_self, h3, Complex.ofReal_zero, Matrix.zero_apply]
  have hTc : T * c = c := sub_eq_zero.mp hu0
  -- hence `R = 1`
  have hCR : cupMat m η * Rᵀ = cupMat m η := by
    ext i j
    have h := congrFun (congrFun hTc (i, j)) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i fun k hk => Finset.sum_eq_zero fun l _ => by
      rw [hT, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right (Ne.symm hk), zero_mul, zero_mul]] at h
    rw [Matrix.mul_apply]
    rw [← show c (i, j) () = cupMat m η i j from rfl, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left rfl, one_mul, Matrix.transpose_apply, mul_comm]
    rfl
  have hR1 : R = 1 := by
    have h : Rᵀ = 1 := by
      calc Rᵀ = (Cb * cupMat m η) * Rᵀ := by rw [hCb, cupMat_snake laws, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc, hCR, hCb, cupMat_snake laws]
    rw [← Matrix.transpose_transpose R, h, Matrix.transpose_one]
  rw [hFc, hR1, Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The standard form of a braided commutative special dagger Frobenius algebra** (Lemma 15.17(b)):
`m τ (mᴴ η) = η`. -/
theorem flip_symmetric_of_braided (hσh : σᴴ = σ) (hσ : σ * σ = 1) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    m * coordFlip N * (mᴴ * η) = η := by
  rw [Matrix.mul_assoc, show mᴴ * η = algCup m η from rfl, flip_cup_eq_cup laws hσh hσ hcomm natMul natUnit,
    algCup, ← Matrix.mul_assoc, laws.special, Matrix.one_mul]

/-- **The standard form** `ηᴴ a = tr L_a` of a braided commutative special dagger Frobenius algebra
(Lemma 15.17(b)). -/
theorem std_of_braided (hσh : σᴴ = σ) (hσ : σ * σ = 1) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace :=
  (std_iff laws).mpr (flip_symmetric_of_braided laws hσh hσ hcomm natMul natUnit)

end Standard

/-! ### The native centre -/

section NativeCentre

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The standard form of the centre of the native vacuum of a fine cut** (Lemma 15.17(b)):
`zUnitᴴ a = tr L_a`. -/
theorem z_std : ∀ a, ((zUnit c)ᴴ * a) () () = (frobeniusLeftAction (zMul c) a).trace :=
  std_of_braided (z_laws c) (zSelf_herm c) (zSelf_sq c) (zMul_zSelf c) (zSelf_natMul c) (zSelf_natUnit c)

end FineCut

end NativeCentre

end SymPlGH.Paper.Section15
