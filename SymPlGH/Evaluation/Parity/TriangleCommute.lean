module

public import SymPlGH.Evaluation.Parity.Triangle

/-!
# From `B₂ = J` to commuting mixed triangles

The four steps listed in `SymPlGH.Evaluation.Parity.Triangle`
(Lemma 33.1, used by Section 16).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.ProjectingSpider SymPlGH.Evaluation.Parity.Channel
open scoped Matrix BigOperators ComplexConjugate

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- A positive semidefinite self-adjoint map whose form vanishes at `E`
kills `E`. -/
theorem eq_zero_of_psd (R : Mat →ₗ[ℂ] Mat) (hsa : ∀ X Y, ip (R X) Y = ip X (R Y))
    (hpsd : ∀ X, 0 ≤ (ip X (R X)).re) {E : Mat} (hE : ip E (R E) = 0) : R E = 0 := by
  set Y := R E
  have hYE : ip E (R Y) = ip Y Y := by rw [← hsa]
  have hEY : ip Y (R E) = ip Y Y := rfl
  have quad : ∀ t : ℝ, 0 ≤ 2 * t * (ip Y Y).re + t ^ 2 * (ip Y (R Y)).re := by
    intro t
    have h := hpsd (E + (t : ℂ) • Y)
    rw [map_add, map_smul, ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left,
      ip_smul_right, ip_smul_right, hE, hYE, hEY] at h
    have hs : star (t : ℂ) = t := Complex.conj_ofReal t
    rw [hs] at h
    have : (0 + (t : ℂ) * ip Y Y + ((t : ℂ) * ip Y Y + (t : ℂ) * ((t : ℂ) * ip Y (R Y)))).re =
        2 * t * (ip Y Y).re + t ^ 2 * (ip Y (R Y)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.zero_re, mul_zero, add_zero]
      ring
    linarith [this ▸ h]
  set N := (ip Y Y).re
  set M := (ip Y (R Y)).re
  have hN : N = nsq Y := by
    simp only [N, ip_self, Complex.ofReal_re]
  have hNnn : 0 ≤ N := hN ▸ nsq_nonneg Y
  have hc : 0 < |M| + 1 := by positivity
  have hN0 : N = 0 := by
    by_contra hne
    have hpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hne)
    set s := N / (|M| + 1) with hs
    have hspos : 0 < s := div_pos hpos hc
    have h1 := quad (-s)
    have h2 : 0 ≤ s * (s * M - 2 * N) := by nlinarith
    have h3 : 0 ≤ s * M - 2 * N := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg hspos hneg]
    have h4 : s * M ≤ s * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) hspos.le
    have h5 : s * |M| ≤ N := by
      rw [hs, div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith [abs_nonneg M]
    linarith
  rw [hN] at hN0
  exact (nsq_eq_zero_iff Y).mp hN0

/-- The form of `T - T²`. -/
theorem ip_T_sub (X : Mat) :
    ip X ((D.T - D.T ∘ₗ D.T) X) = ip (D.Q X) (D.Q X) - ip (D.T X) (D.T X) := by
  rw [LinearMap.sub_apply, ip_sub_right, LinearMap.comp_apply, ← D.ip_T, ← D.ip_T, D.ip_T_left]

/-- The triangle map is `Q*` after `Q`. -/
theorem T_eq_Qs_Q (X : Mat) : D.T X = D.Qs (D.Q X) := rfl

/-- `T - T²` is self-adjoint for the inner product. -/
theorem T_sub_selfAdjoint (X Y : Mat) :
    ip ((D.T - D.T ∘ₗ D.T) X) Y = ip X ((D.T - D.T ∘ₗ D.T) Y) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, ip_sub_left, ip_sub_right, LinearMap.comp_apply,
    LinearMap.comp_apply, D.ip_T, D.ip_T, D.ip_T]

/-- `T - T²` is positive semidefinite. -/
theorem T_sub_psd (X : Mat) : 0 ≤ (ip X ((D.T - D.T ∘ₗ D.T) X)).re := by
  rw [ip_T_sub, ip_self, ip_self, D.T_eq_Qs_Q]
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  linarith [D.nsq_Qs_le (D.Q X)]

/-- When `B₂ = J`, `T - T²` vanishes on the matrix units. -/
theorem T_sub_unit (hB : ∀ a b, D.B2 a b = 1) (a b : Fin n) :
    ip (unit a b) ((D.T - D.T ∘ₗ D.T) (unit a b)) = 0 := by
  have h := hB a b
  rw [B2_eq] at h
  have : ip (D.T (unit a b)) (D.T (unit a b)) = (n : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right h
  rw [ip_T_sub, D.ip_Q_unit, this, sub_self]

/-- **Step 1**: `B₂ = J` makes `T` idempotent. -/
theorem T_idem_of_B2 (hB : ∀ a b, D.B2 a b = 1) : D.T ∘ₗ D.T = D.T := by
  refine (linearMap_ext_unit fun a b => ?_).symm
  have := eq_zero_of_psd _ D.T_sub_selfAdjoint D.T_sub_psd (D.T_sub_unit hB a b)
  rw [LinearMap.sub_apply] at this
  exact sub_eq_zero.mp this

/-- **Step 2**: an idempotent `T` equals `Q`. -/
theorem Q_eq_T (hT : D.T ∘ₗ D.T = D.T) : D.Q = D.T := by
  have hTT : ∀ X, D.T (D.T X) = D.T X := fun X => congrArg (· X) hT
  ext1 X
  set Y := D.T X
  set Z := X - D.T X
  have hX : X = Y + Z := by simp [Y, Z]
  have hZ : D.T Z = 0 := by simp [Z, hTT]
  have hY : D.T Y = Y := hTT X
  have hQZ : D.Q Z = 0 := by
    apply eq_zero_of_ip_self
    rw [← D.ip_T_left, hZ, ip_zero_left]
  have hQY : D.Q Y = Y := by
    have hnorm : nsq (D.Q Y) = nsq Y := by
      have h := D.ip_T_left Y Y
      rw [hY, ip_self, ip_self] at h
      exact_mod_cast h.symm
    have hconj := conj_eq_avg_of_nsq_eq D.U D.U_conjTranspose_mul D.order_pos Y hnorm
    have hmul : ∀ a, D.U a * Y = D.Q Y * D.U a := by
      intro a
      have := congrArg (fun M : Mat => M * D.U a) (hconj a)
      rw [Matrix.mul_assoc, D.U_conjTranspose_mul, Matrix.mul_one] at this
      exact this
    have hsum : (∑ a, D.U a) * Y = D.Q Y * ∑ a, D.U a := by
      rw [Finset.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hmul a
    rw [D.sum_U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at hsum
    exact (smul_right_injective _ D.scale_ne_zero hsum).symm
  rw [hX, map_add, hQZ, hQY, add_zero]

/-- The Choi pairing of a map `Φ` with a matrix `R`. -/
def cf (R : Mat) (Φ : Mat → Mat) : ℂ :=
  ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
    star (R p.1.1 p.1.2) * Φ (unit p.1.2 p.2.2) p.1.1 p.2.1 * R p.2.1 p.2.2

/-- The commutation form of a scaled sum. -/
theorem cf_sum {ι : Type*} [Fintype ι] (R : Mat) (c : ℂ) (f : ι → Mat → Mat) :
    cf R (fun X => c • ∑ m, f m X) = c * ∑ m, cf R (f m) := by
  unfold cf
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The Choi pairing of one conjugation is `|⟨R, K⟩|²`. -/
theorem cf_single (R K : Mat) : cf R (fun X => K * X * Kᴴ) = ip R K * star (ip R K) := by
  unfold cf
  simp only [conj_unit_apply]
  rw [Fintype.sum_prod_type]
  have hip : ip R K = ∑ p : Fin n × Fin n, star (R p.1 p.2) * K p.1 p.2 := by
    rw [ip_apply, Finset.sum_comm, Fintype.sum_prod_type]
  rw [hip, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [star_mul, star_star]
  ring

/-- The Choi pairing of a mixture of conjugations. -/
theorem cf_conj {ι : Type*} [Fintype ι] (R : Mat) (c : ℂ) (K : ι → Mat) :
    cf R (fun X => c • ∑ m, K m * X * (K m)ᴴ) = c * ∑ m, ip R (K m) * star (ip R (K m)) := by
  rw [cf_sum R c (fun m X => K m * X * (K m)ᴴ)]
  simp only [cf_single]

/-- The square of `Q`. -/
theorem Q_Q_apply (X : Mat) : D.Q (D.Q X) =
    ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • ∑ p : Fin n × Fin n,
      (D.U p.1 * D.U p.2) * X * (D.U p.1 * D.U p.2)ᴴ := by
  simp only [Q, avg_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum, smul_smul, Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **The Kraus identity** at `Q² = Q`. -/
theorem kraus_identity (hQ : ∀ X, D.Q (D.Q X) = D.Q X) (R : Mat) :
    ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) * ∑ p : Fin n × Fin n,
        ip R (D.U p.1 * D.U p.2) * star (ip R (D.U p.1 * D.U p.2)) =
      (n : ℂ)⁻¹ * ∑ c, ip R (D.U c) * star (ip R (D.U c)) := by
  rw [← cf_conj, ← cf_conj]
  congr 1
  funext X
  rw [← D.Q_Q_apply, hQ]
  rfl

/-- `z * star z` is the squared modulus of `z`. -/
theorem ip_mul_star_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  exact Complex.mul_conj z

/-- **Step 3**: at `Q² = Q` every product `U_a U_b` is orthogonal to
whatever is orthogonal to all `U_c`. -/
theorem ip_mul_eq_zero (hQ : ∀ X, D.Q (D.Q X) = D.Q X) (R : Mat)
    (hR : ∀ c, ip R (D.U c) = 0) (a b : Fin n) : ip R (D.U a * D.U b) = 0 := by
  have h := D.kraus_identity hQ R
  simp only [hR, zero_mul, Finset.sum_const_zero, mul_zero] at h
  have hn2 : ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) ≠ 0 := by
    have := D.n_ne_zero
    simp [this]
  have hsum := (mul_eq_zero.mp h).resolve_left hn2
  simp only [ip_mul_star_self] at hsum
  have hsum' : ∑ p : Fin n × Fin n, Complex.normSq (ip R (D.U p.1 * D.U p.2)) = 0 := by
    exact_mod_cast hsum
  have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Complex.normSq_nonneg _).mp hsum' (a, b)
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

/-- Each `U b` sends the all-ones vector to the scaled basis vector at `b`. -/
theorem mulVec_ones (b : Fin n) : D.U b *ᵥ (fun _ => 1) = Pi.single b D.scale := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [D.U_row_sum]
  by_cases h : b = i
  · subst h; simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- **Step 4**: `Q² = Q` makes the mixed triangle matrices commute. -/
theorem commute_of_Q_idem (hQ : ∀ X, D.Q (D.Q X) = D.Q X) (a b : Fin n) :
    Commute (D.U a) (D.U b) := by
  set P := D.U a * D.U b - D.U b * D.U a
  set lam : Fin n → ℂ := fun c => (n : ℂ)⁻¹ * ip (D.U c) P
  set R := P - ∑ c, lam c • D.U c
  have hRU : ∀ d, ip R (D.U d) = 0 := by
    intro d
    rw [ip_conj]
    have : ip (D.U d) R = 0 := by
      simp only [R, ip_sub_right, ip_sum_right, ip_smul_right, D.ip_U_U, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, lam]
      field_simp [D.n_ne_zero]
      ring
    rw [this, star_zero]
  have hRP : ip R P = 0 := by
    rw [ip_sub_right, D.ip_mul_eq_zero hQ R hRU, D.ip_mul_eq_zero hQ R hRU, sub_zero]
  have hRR : ip R R = 0 := by
    conv_rhs => rw [← hRP]
    have : ip R R = ip R P - ∑ c, lam c * ip R (D.U c) := by
      simp only [R, ip_sub_right, ip_sum_right, ip_smul_right]
    rw [this]
    simp [hRU]
  have hR0 : R = 0 := eq_zero_of_ip_self R hRR
  have hP : P = ∑ c, lam c • D.U c := sub_eq_zero.mp hR0
  have hPη : P *ᵥ (fun _ => 1) = 0 := by
    simp only [P, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mulVec_ones]
    funext i
    simp only [Pi.sub_apply, Matrix.mulVec_single, Pi.zero_apply]
    change D.U a i b * D.scale - D.U b i a * D.scale = 0
    rw [D.U_swap a i b, sub_self]
  have hlam : ∀ c, lam c = 0 := by
    intro c
    have := congrFun hPη c
    rw [hP, Matrix.sum_mulVec] at this
    simp only [Matrix.smul_mulVec, mulVec_ones, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right D.scale_ne_zero
  have : P = 0 := by
    rw [hP]
    simp [hlam]
  exact sub_eq_zero.mp this

/-- **The basis test is forced by `B₂ = J`** (Lemma 33.1). -/
theorem commute_of_B2 (hB : ∀ a b, D.B2 a b = 1) (a b : Fin n) : Commute (D.U a) (D.U b) := by
  have hT := D.T_idem_of_B2 hB
  have hQT := D.Q_eq_T hT
  apply D.commute_of_Q_idem _ a b
  intro X
  rw [hQT]
  exact congrArg (· X) hT

end TriangleData

end SymPlGH.Evaluation.Parity
