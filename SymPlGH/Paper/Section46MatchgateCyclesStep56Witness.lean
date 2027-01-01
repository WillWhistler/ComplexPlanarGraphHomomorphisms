module

public import SymPlGH.Paper.Section46MatchgateCyclesStep56Poly
public import SymPlGH.Paper.Section46MatchgateCyclesStep2

/-!
# Lemma 46.7: generic members of both parities

The two generic members of `𝒢` in the density step of the proof of Lemma 46.7:
`D_t = diag(∏_{i ∈ α} t_i)` with `t_j = j + 2` (even), and `γ_{(0,0)} D_t` with `t_j = j + 1`
(odd). For `D_t`, `D_t a_j = t_j⁻¹ a_j D_t` and `D_t a_j† = t_j a_j† D_t` (46.action), so `Q` has
the eigenvectors of `a_j†`, `a_j` with the eigenvalues `t_j^{±1}`; for `γ_{(0,0)} D_t` the
eigenvalues are `1`, `-1` (on `γ_{(0,0)}`, `γ_{(0,1)}`) and `-t_j^{±1}`, `j ≥ 1`.

* `isGenericMG_of_eigen`: `A ∈ 𝒢` invertible with `2l` eigenrelations `A γ(v_k) = λ_k γ(v_k) A`,
  `v_k ≠ 0`, `λ` injective, is generic.
* `exists_generic_witness`: for every set `U` of `2l` bits there are a function `Γ_W` satisfying
  (27.mgi) with `A_{Γ_W}` generic and a set `U₀` with `Γ_W(U₀) ≠ 0` and `|U ∆ U₀|` even.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial
open scoped Kronecker symmDiff

variable {l : ℕ}

/-! ## Commuting with `Λ` -/

/-- If `D X = a X D` and `D Y = b Y D` with `ab = 1`, then `D ⊗ D` commutes with `X ⊗ Y`. -/
theorem kronecker_commute_of_scaled {ι : Type} [Fintype ι] [DecidableEq ι]
    {D X Y : Matrix ι ι ℂ} {a b : ℂ} (hab : a * b = 1) (hX : D * X = a • (X * D))
    (hY : D * Y = b • (Y * D)) : (X ⊗ₖ Y) * (D ⊗ₖ D) = (D ⊗ₖ D) * (X ⊗ₖ Y) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX, hY, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, hab, one_smul]

/-! ## Parity -/

theorem parityOp_conj_annihilation (j : Fin l) :
    parityOp l * annihilation l j * parityOp l = -annihilation l j := by
  ext S T
  simp only [parityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    annihilation_apply]
  split_ifs with h
  · obtain ⟨hj, rfl⟩ := h
    rw [← Finset.card_erase_add_one hj, pow_succ]
    have hsq : ((-1 : ℂ) ^ (T.erase j).card) * (-1) ^ (T.erase j).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(jwSign T j)) * hsq
  · simp

theorem parityOp_conj_creation (j : Fin l) :
    parityOp l * creation l j * parityOp l = -creation l j := by
  have h := congrArg Matrix.transpose (parityOp_conj_annihilation (l := l) j)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, parityOp, Matrix.diagonal_transpose,
    Matrix.transpose_neg, ← Matrix.mul_assoc] at h
  exact h

theorem parityOp_conj_majorana (k : MajoranaIndex l) :
    parityOp l * majorana l k * parityOp l = -majorana l k := by
  unfold majorana
  split_ifs
  · rw [Matrix.mul_add, Matrix.add_mul, parityOp_conj_annihilation, parityOp_conj_creation,
      neg_add]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      parityOp_conj_annihilation, parityOp_conj_creation]
    simp only [smul_sub, smul_neg]
    abel

/-- Every Majorana operator lies in `𝒢`. -/
theorem majorana_mem_matchgateClass (k₀ : MajoranaIndex l) : majorana l k₀ ∈ matchgateClass l := by
  refine ⟨Or.inr (parityOp_conj_majorana k₀), ?_⟩
  rw [lambdaOp_eq_majorana, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := majorana_anticomm l k₀ k
  by_cases hk : k₀ = k
  · subst hk; rfl
  · rw [ite_eq_right hk] at h
    have h' : majorana l k₀ * majorana l k = (-1 : ℂ) • (majorana l k * majorana l k₀) := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h
    exact kronecker_commute_of_scaled (by norm_num) h' h'

/-! ## The diagonal members `D_t` -/

/-- `D_t = diag(∏_{i ∈ α} t_i)`. -/
noncomputable def diagT (l : ℕ) (t : Fin l → ℂ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.diagonal fun α => ∏ i ∈ α, t i

theorem diagT_mul_annihilation (t : Fin l → ℂ) (ht : ∀ i, t i ≠ 0) (j : Fin l) :
    diagT l t * annihilation l j = (t j)⁻¹ • (annihilation l j * diagT l t) := by
  ext S T
  simp only [diagT, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    annihilation_apply]
  split_ifs with h
  · obtain ⟨hj, rfl⟩ := h
    rw [← Finset.mul_prod_erase T t hj]
    have := ht j
    field_simp
  · simp

theorem diagT_mul_creation (t : Fin l → ℂ) (j : Fin l) :
    diagT l t * creation l j = t j • (creation l j * diagT l t) := by
  ext S T
  simp only [diagT, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    creation_apply]
  split_ifs with h
  · obtain ⟨hj, rfl⟩ := h
    rw [← Finset.mul_prod_erase S t hj]
    ring
  · simp

theorem diagT_mem_matchgateClass (t : Fin l → ℂ) (ht : ∀ i, t i ≠ 0) :
    diagT l t ∈ matchgateClass l := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [parityOp, diagT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext S
    have hsq : ((-1 : ℂ) ^ S.card) * (-1) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (∏ i ∈ S, t i) * hsq
  · rw [lambdaOp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.add_mul, Matrix.mul_add]
    congr 1
    · exact kronecker_commute_of_scaled (inv_mul_cancel₀ (ht j))
        (diagT_mul_annihilation t ht j) (diagT_mul_creation t j)
    · exact kronecker_commute_of_scaled (mul_inv_cancel₀ (ht j))
        (diagT_mul_creation t j) (diagT_mul_annihilation t ht j)

theorem isUnit_diagT (t : Fin l → ℂ) (ht : ∀ i, t i ≠ 0) : IsUnit (diagT l t) := by
  rw [Matrix.isUnit_iff_isUnit_det, diagT, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun S _ => Finset.prod_ne_zero_iff.2 fun i _ => ht i

/-! ## Majorana vectors of `a_j†` and `a_j` -/

/-- `a_j† = γ(½ e_{(j,0)} + (i/2) e_{(j,1)})`. -/
noncomputable def vPlus (l : ℕ) (j : Fin l) : MajoranaIndex l → ℂ :=
  (1 / 2 : ℂ) • Pi.single (j, 0) 1 + (Complex.I / 2) • Pi.single (j, 1) 1

/-- `a_j = γ(½ e_{(j,0)} - (i/2) e_{(j,1)})`. -/
noncomputable def vMinus (l : ℕ) (j : Fin l) : MajoranaIndex l → ℂ :=
  (1 / 2 : ℂ) • Pi.single (j, 0) 1 - (Complex.I / 2) • Pi.single (j, 1) 1

theorem majoranaOf_single (k : MajoranaIndex l) : majoranaOf l (Pi.single k 1) = majorana l k := by
  rw [majoranaOf_eq_cliffordSum, Clifford.cliffordSum_single]

theorem majorana_zero (j : Fin l) : majorana l (j, 0) = annihilation l j + creation l j := by
  simp [majorana]

theorem majorana_one (j : Fin l) :
    majorana l (j, 1) = Complex.I • (annihilation l j - creation l j) := by
  simp [majorana]

theorem majoranaOf_vPlus (j : Fin l) : majoranaOf l (vPlus l j) = creation l j := by
  rw [vPlus, majoranaOf_eq_cliffordSum, Clifford.cliffordSum_add, Clifford.cliffordSum_smul,
    Clifford.cliffordSum_smul, ← majoranaOf_eq_cliffordSum, ← majoranaOf_eq_cliffordSum,
    majoranaOf_single, majoranaOf_single, majorana_zero, majorana_one, smul_smul]
  have hI : Complex.I / 2 * Complex.I = -1 / 2 := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I]
  rw [hI]
  module

theorem majoranaOf_vMinus (j : Fin l) : majoranaOf l (vMinus l j) = annihilation l j := by
  rw [vMinus, sub_eq_add_neg, ← neg_smul, majoranaOf_eq_cliffordSum, Clifford.cliffordSum_add,
    Clifford.cliffordSum_smul, Clifford.cliffordSum_smul, ← majoranaOf_eq_cliffordSum,
    ← majoranaOf_eq_cliffordSum, majoranaOf_single, majoranaOf_single, majorana_zero,
    majorana_one, smul_smul]
  have hI : -(Complex.I / 2) * Complex.I = 1 / 2 := by
    rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]; ring
  rw [hI]
  module

theorem vPlus_ne_zero (j : Fin l) : vPlus l j ≠ 0 := by
  intro h
  have := congrFun h (j, 0)
  simp [vPlus] at this

theorem vMinus_ne_zero (j : Fin l) : vMinus l j ≠ 0 := by
  intro h
  have := congrFun h (j, 0)
  simp [vMinus] at this

/-! ## Genericity from eigenrelations -/

theorem eq_zero_of_majoranaOf_eq_zero {w : MajoranaIndex l → ℂ} (h : majoranaOf l w = 0) :
    w = 0 := by
  funext m
  have ht := Clifford.trace_cliffordSum_mul (isClifford_majorana l) (Pi.single m 1) w
  rw [← majoranaOf_eq_cliffordSum, ← majoranaOf_eq_cliffordSum, h, Matrix.mul_zero,
    Matrix.trace_zero, single_dotProduct, one_mul] at ht
  have hc : (Fintype.card (Finset (Fin l)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.1 ht.symm).resolve_left hc

/-- `A ∈ 𝒢` invertible, with `A γ(v_k) = λ_k γ(v_k) A` for `2l` nonzero vectors `v_k` and
pairwise different `λ_k`, is generic. -/
theorem isGenericMG_of_eigen {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) (hU : IsUnit A) (v : MajoranaIndex l → MajoranaIndex l → ℂ)
    (lam : MajoranaIndex l → ℂ) (hv : ∀ k, v k ≠ 0) (hlam : Function.Injective lam)
    (heig : ∀ k, A * majoranaOf l (v k) = lam k • (majoranaOf l (v k) * A)) :
    IsGenericMG l A := by
  obtain ⟨Q, hQ, hAQ⟩ := step3_orthogonal hA hU
  refine ⟨hU, Q, hQ, hAQ, ?_⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hU
  have hQv : ∀ k, Q *ᵥ v k = lam k • v k := by
    intro k
    have h1 : majoranaOf l (Q *ᵥ v k + (-lam k) • v k) * A = 0 := by
      rw [majoranaOf_eq_cliffordSum, Clifford.cliffordSum_add, Clifford.cliffordSum_smul,
        ← majoranaOf_eq_cliffordSum, ← majoranaOf_eq_cliffordSum, Matrix.add_mul,
        Matrix.smul_mul, ← hAQ, heig k, neg_smul, add_neg_cancel]
    have h2 : majoranaOf l (Q *ᵥ v k + (-lam k) • v k) = 0 := by
      have := congrArg (· * A⁻¹) h1
      simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet, Matrix.zero_mul] using this
    have h3 := eq_zero_of_majoranaOf_eq_zero h2
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
    exact h3
  have hroot : ∀ k, Q.charpoly.IsRoot (lam k) := by
    intro k
    rw [IsRoot, eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v k, hv k, ?_⟩
    rw [Matrix.sub_mulVec, hQv k, Matrix.scalar_apply]
    funext m
    simp
  have hne : Q.charpoly ≠ 0 := (charpoly_monic Q).ne_zero
  let s : Finset ℂ := univ.map ⟨lam, hlam⟩
  have hle : s.val ≤ Q.charpoly.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
    exact (mem_roots hne).2 (hroot k)
  have hcard : Q.charpoly.roots.card ≤ s.val.card := by
    rw [Finset.card_val, Finset.card_map, Finset.card_univ, ← charpoly_natDegree_eq_dim Q]
    exact card_roots' _
  have heq := Multiset.eq_of_le_of_card_le hle hcard
  rw [← nodup_roots_iff_of_splits hne (IsAlgClosed.splits _), ← heq]
  exact s.nodup

/-! ## The two witnesses -/

/-- The even witness `D_t` with `t_j = j + 2`. -/
noncomputable def evenWitness (l : ℕ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  diagT l fun j => (j : ℂ) + 2

theorem tEven_ne_zero (j : Fin l) : ((j : ℂ) + 2) ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero (j + 1))

theorem tOdd_ne_zero (j : Fin l) : ((j : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero j)

theorem evenWitness_generic : IsGenericMG l (evenWitness l) := by
  refine isGenericMG_of_eigen (diagT_mem_matchgateClass _ tEven_ne_zero)
    (isUnit_diagT _ tEven_ne_zero)
    (fun k => if k.2 = 0 then vPlus l k.1 else vMinus l k.1)
    (fun k => if k.2 = 0 then (k.1 : ℂ) + 2 else ((k.1 : ℂ) + 2)⁻¹) ?_ ?_ ?_
  · rintro ⟨j, b⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simpa using vPlus_ne_zero j
    · simpa using vMinus_ne_zero j
  · rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have hj := tEven_ne_zero j
    have hj' := tEven_ne_zero j'
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    all_goals simp at h
    · exact Prod.ext (Fin.ext (by exact_mod_cast h)) rfl
    · field_simp at h
      have : ((j : ℕ) + 2) * ((j' : ℕ) + 2) = 1 := by exact_mod_cast h
      nlinarith
    · field_simp at h
      have : ((j : ℕ) + 2) * ((j' : ℕ) + 2) = 1 := by exact_mod_cast h.symm
      nlinarith
    · exact Prod.ext (Fin.ext (by exact_mod_cast h)) rfl
  · rintro ⟨j, b⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · rw [ite_eq_left rfl, ite_eq_left rfl,
        majoranaOf_vPlus]
      exact diagT_mul_creation _ j
    · rw [ite_eq_right (by simp),
        ite_eq_right (by simp), majoranaOf_vMinus]
      exact diagT_mul_annihilation _ tEven_ne_zero j

/-- The mode `0`, for `l ≥ 1`. -/
def modeZero (hl : 0 < l) : Fin l := ⟨0, hl⟩

/-- The odd witness `γ_{(0,0)} D_t` with `t_j = j + 1`. -/
noncomputable def oddWitness (l : ℕ) (hl : 0 < l) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  majorana l (modeZero hl, 0) * diagT l fun j => (j : ℂ) + 1

private theorem anticomm_neg {X Y : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (h : X * Y + Y * X = 0) : X * Y = -(Y * X) := eq_neg_of_add_eq_zero_left h

theorem majorana_zero_mul_annihilation (hl : 0 < l) {j : Fin l} (hj : j ≠ modeZero hl) :
    majorana l (modeZero hl, 0) * annihilation l j =
      -(annihilation l j * majorana l (modeZero hl, 0)) := by
  apply anticomm_neg
  have h1 := annihilation_anticomm l (modeZero hl) j
  have h2 := creation_annihilation_anticomm l (modeZero hl) j
  rw [ite_eq_right (Ne.symm hj)] at h2
  rw [majorana_zero, Matrix.add_mul, Matrix.mul_add]
  calc _ = (annihilation l (modeZero hl) * annihilation l j +
        annihilation l j * annihilation l (modeZero hl)) +
      (creation l (modeZero hl) * annihilation l j +
        annihilation l j * creation l (modeZero hl)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

theorem majorana_zero_mul_creation (hl : 0 < l) {j : Fin l} (hj : j ≠ modeZero hl) :
    majorana l (modeZero hl, 0) * creation l j =
      -(creation l j * majorana l (modeZero hl, 0)) := by
  apply anticomm_neg
  have h1 := annihilation_creation_anticomm l (modeZero hl) j
  have h2 := creation_anticomm l (modeZero hl) j
  rw [ite_eq_right (Ne.symm hj)] at h1
  rw [majorana_zero, Matrix.add_mul, Matrix.mul_add]
  calc _ = (annihilation l (modeZero hl) * creation l j +
        creation l j * annihilation l (modeZero hl)) +
      (creation l (modeZero hl) * creation l j +
        creation l j * creation l (modeZero hl)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

theorem oddWitness_mem (hl : 0 < l) : oddWitness l hl ∈ matchgateClass l :=
  matchgateClass_mul_mem (majorana_mem_matchgateClass _) (diagT_mem_matchgateClass _ tOdd_ne_zero)

theorem isUnit_oddWitness (hl : 0 < l) : IsUnit (oddWitness l hl) := by
  refine IsUnit.mul ?_ (isUnit_diagT _ tOdd_ne_zero)
  have h := majorana_anticomm l (modeZero hl, 0) (modeZero hl, 0)
  rw [ite_eq_left rfl, ← two_smul ℂ (majorana l _ * majorana l _)] at h
  have h1 : majorana l (modeZero hl, 0) * majorana l (modeZero hl, 0) = 1 :=
    smul_right_injective _ two_ne_zero h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at h2
  exact left_ne_zero_of_mul_eq_one h2

/-- The eigenvalues of the odd witness, as real numbers. -/
noncomputable def oddMu (k : MajoranaIndex l) : ℝ :=
  if (k.1 : ℕ) = 0 then (if k.2 = 0 then 1 else -1) else
    if k.2 = 0 then -((k.1 : ℕ) + 1 : ℝ) else -((k.1 : ℕ) + 1 : ℝ)⁻¹

theorem oddMu_injective : Function.Injective (oddMu (l := l)) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  simp only [oddMu] at h
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
  all_goals by_cases e : (j : ℕ) = 0 <;> by_cases e' : (j' : ℕ) = 0
  all_goals simp only [e, e', ite_true, ite_false, Fin.isValue,
    (show ¬ ((1 : Fin 2) = 0) by decide)] at h
  all_goals first
    | have rj : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast e
    | have rj : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e
  all_goals first
    | have rj' : ((j' : ℕ) : ℝ) = 0 := by exact_mod_cast e'
    | have rj' : (1 : ℝ) ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e'
  all_goals first
    | (exfalso; norm_num at h; done)
    | (exfalso; field_simp at h; nlinarith)
    | exact Prod.ext (Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = (j' : ℕ)))) rfl
    | exact Prod.ext (Fin.ext (by
        exact_mod_cast (by field_simp at h; linarith : ((j : ℕ) : ℝ) = (j' : ℕ)))) rfl

theorem oddWitness_generic (hl : 0 < l) : IsGenericMG l (oddWitness l hl) := by
  set j₀ := modeZero hl
  set D := diagT l fun j => (j : ℂ) + 1
  have ht0 : ((j₀ : ℕ) : ℂ) + 1 = 1 := by simp [j₀, modeZero]
  have hDa : D * annihilation l j₀ = annihilation l j₀ * D := by
    rw [diagT_mul_annihilation _ tOdd_ne_zero, ht0, inv_one, one_smul]
  have hDc : D * creation l j₀ = creation l j₀ * D := by
    rw [diagT_mul_creation, ht0, one_smul]
  have hD0 : D * majorana l (j₀, 0) = majorana l (j₀, 0) * D := by
    rw [majorana_zero, Matrix.mul_add, Matrix.add_mul, hDa, hDc]
  have hD1 : D * majorana l (j₀, 1) = majorana l (j₀, 1) * D := by
    rw [majorana_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hDa, hDc]
  have h01 : majorana l (j₀, 0) * majorana l (j₀, 1) =
      -(majorana l (j₀, 1) * majorana l (j₀, 0)) := by
    have h := majorana_anticomm l (j₀, 0) (j₀, 1)
    rw [ite_eq_right (by simp)] at h
    exact anticomm_neg h
  have hj0 : ∀ j : Fin l, (j : ℕ) = 0 → j = j₀ := fun j h => Fin.ext h
  have hj0' : ∀ j : Fin l, ¬ (j : ℕ) = 0 → j ≠ j₀ := fun j h e => h (by rw [e]; rfl)
  refine isGenericMG_of_eigen (oddWitness_mem hl) (isUnit_oddWitness hl)
    (fun k => if (k.1 : ℕ) = 0 then Pi.single k 1 else
      if k.2 = 0 then vPlus l k.1 else vMinus l k.1)
    (fun k => ((oddMu k : ℝ) : ℂ)) ?_ (Complex.ofReal_injective.comp oddMu_injective) ?_
  · rintro ⟨j, b⟩
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ite_true]
      intro h
      have := congrFun h (j, b)
      simp at this
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      · simpa [hj] using vPlus_ne_zero j
      · simpa [hj] using vMinus_ne_zero j
  · rintro ⟨j, b⟩
    by_cases hj : (j : ℕ) = 0
    · obtain rfl := hj0 j hj
      obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      · simp only [hj, ite_true, majoranaOf_single, oddMu, Complex.ofReal_one, one_smul,
          oddWitness]
        rw [Matrix.mul_assoc, hD0]
      · simp only [hj, ite_true, (show ¬ ((1 : Fin 2) = 0) by decide), ite_false,
          majoranaOf_single, oddMu, Complex.ofReal_neg, Complex.ofReal_one, oddWitness]
        rw [Matrix.mul_assoc, hD1, ← Matrix.mul_assoc, h01, neg_smul, one_smul, Matrix.neg_mul,
          Matrix.mul_assoc]
    · have hj' := hj0' j hj
      obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      · simp only [hj, ite_false, ite_true, majoranaOf_vPlus, oddMu, oddWitness]
        push_cast
        rw [Matrix.mul_assoc, diagT_mul_creation, Matrix.mul_smul, ← Matrix.mul_assoc,
          majorana_zero_mul_creation hl hj', Matrix.neg_mul, smul_neg, ← neg_smul,
          Matrix.mul_assoc]
      · simp only [hj, ite_false, (show ¬ ((1 : Fin 2) = 0) by decide), majoranaOf_vMinus,
          oddMu, oddWitness]
        push_cast
        rw [Matrix.mul_assoc, diagT_mul_annihilation _ tOdd_ne_zero, Matrix.mul_smul,
          ← Matrix.mul_assoc, majorana_zero_mul_annihilation hl hj', Matrix.neg_mul, smul_neg,
          ← neg_smul, Matrix.mul_assoc]

end SymPlGH.Paper.MatchgateCycles
