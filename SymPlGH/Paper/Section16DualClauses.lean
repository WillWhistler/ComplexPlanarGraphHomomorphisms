module

public import SymPlGH.Evaluation.Parity.Channel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SymPlGH.Paper.Section16SlicesClauses

/-!
# Lemma 16.6 (the matrix `Y₂`), clauses (a) and (b), for any family of slices

Let `S_1, …, S_m` be unitary matrices of order `m` with `∑_a S_a = √m I` and `S_a e_{a'} = S_{a'} e_a`
for all `a, a'` (`SliceFamily`). Put `𝒯(X) = (1/m) ∑_a S_a X S_a^*` (`avgMap`), its adjoint for the
trace inner product (`avgMapAdj`), and `Y₂(a, a') = m ‖𝒯^* 𝒯 (e_a e_{a'}^*)‖²` (`ytwo`, with
`𝒯^* 𝒯 = avgGram`).

* (a) `SliceFamily.dual_a`: `𝒯(e_a e_{a'}^*) = (1/m) S_a S_{a'}^*`, so `‖𝒯(e_a e_{a'}^*)‖² = 1/m`, and
  `Y₂` has positive entries and unit diagonal.
* (b) `SliceFamily.dual_b`: if `𝒯` is idempotent, the `S_a` commute; and `𝒯` is idempotent if
  `Y₂ = J`.

The argument is that of `SymPlGH.Evaluation.Parity.TriangleData` for the slices of a Hadamard matrix;
it uses of the slices only that they are unitary, sum to `√m I` and satisfy the base symmetry.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option autoImplicit false
noncomputable section

namespace SymPlGH.Paper.Faces

open SymPlGH.Evaluation.Parity.Channel
open scoped Matrix BigOperators ComplexConjugate

/-- **A family of slices**: `m` unitary matrices of order `m` with sum `√m I` and the base symmetry
`S_a e_{a'} = S_{a'} e_a` (entrywise `S_a(i, a') = S_{a'}(i, a)`). -/
structure SliceFamily (n : ℕ) where
  U : Fin n → Matrix (Fin n) (Fin n) ℂ
  order_pos : 0 < n
  unitary : ∀ a, U a * (U a)ᴴ = 1
  swap : ∀ a i b, U a i b = U b i a
  sum : ∑ a, U a = ((Real.sqrt n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

namespace SliceFamily

variable {n : ℕ} (D : SliceFamily n)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- `√m`. -/
def sliceScale (_ : SliceFamily n) : ℂ := ((Real.sqrt n : ℝ) : ℂ)

theorem sliceScale_sq : D.sliceScale ^ 2 = (n : ℂ) := by
  simp only [sliceScale]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem sliceScale_ne_zero : D.sliceScale ≠ 0 := by
  intro h
  have := D.sliceScale_sq
  rw [h] at this
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'
  exact hn (by simpa using this.symm)

theorem n_ne_zero (D : SliceFamily n) : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'

private theorem U_mul_conjTranspose (a : Fin n) : D.U a * (D.U a)ᴴ = 1 := D.unitary a

private theorem U_conjTranspose_mul (a : Fin n) : (D.U a)ᴴ * D.U a = 1 :=
  mul_eq_one_comm.mp (D.unitary a)

private theorem U_swap (a i b : Fin n) : D.U a i b = D.U b i a := D.swap a i b

private theorem sum_U : ∑ a, D.U a = D.sliceScale • (1 : Mat) := D.sum

private theorem U_row_sum (b i : Fin n) : ∑ k, D.U b i k = if b = i then D.sliceScale else 0 := by
  have h := congrFun (congrFun D.sum i) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  simp_rw [D.swap b i]
  rw [h]
  by_cases hb : b = i
  · subst hb; simp [sliceScale]
  · simp [hb, Ne.symm hb]

private theorem ip_U_U (a b : Fin n) : ip (D.U a) (D.U b) = if a = b then (n : ℂ) else 0 := by
  rw [ip_apply]
  have e : ∀ i j, star (D.U a i j) * D.U b i j = star (D.U j i a) * D.U j i b := by
    intro i j; rw [D.swap a i j, D.swap b i j]
  simp_rw [e]
  have h : ∀ j, ∑ i, star (D.U j i a) * D.U j i b = if a = b then 1 else 0 := by
    intro j
    have := congrFun (congrFun (D.U_conjTranspose_mul j) a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  simp_rw [h]
  by_cases hab : a = b <;> simp [hab]

/-- `Q`. -/
def avgMap : Mat →ₗ[ℂ] Mat := avg D.U

/-- `Q*`. -/
def avgMapAdj : Mat →ₗ[ℂ] Mat := avg (adjFam D.U)

/-- `T = Q* Q`. -/
def avgGram : Mat →ₗ[ℂ] Mat := D.avgMapAdj ∘ₗ D.avgMap

private theorem adj_unitary (a : Fin n) : (adjFam D.U a)ᴴ * adjFam D.U a = 1 := by
  simp only [adjFam, Matrix.conjTranspose_conjTranspose]
  exact D.U_mul_conjTranspose a

private theorem ip_Q (X Y : Mat) : ip (D.avgMap X) Y = ip X (D.avgMapAdj Y) := ip_avg D.U X Y

private theorem ip_Qs (X Y : Mat) : ip (D.avgMapAdj X) Y = ip X (D.avgMap Y) := by
  have := ip_avg (adjFam D.U) X Y
  rwa [show adjFam (adjFam D.U) = D.U from funext fun a => by
    simp [adjFam]] at this

private theorem ip_T_left (X Y : Mat) : ip (D.avgGram X) Y = ip (D.avgMap X) (D.avgMap Y) := by
  simp only [avgGram, LinearMap.comp_apply]
  exact D.ip_Qs _ _

private theorem ip_T (X Y : Mat) : ip (D.avgGram X) Y = ip X (D.avgGram Y) := by
  rw [ip_T_left, D.ip_Q]
  rfl

private theorem nsq_Q_le (X : Mat) : nsq (D.avgMap X) ≤ nsq X :=
  nsq_avg_le D.U D.U_conjTranspose_mul D.order_pos X

private theorem nsq_Qs_le (X : Mat) : nsq (D.avgMapAdj X) ≤ nsq X :=
  nsq_avg_le (adjFam D.U) D.adj_unitary D.order_pos X

/-- The matrix matUnit `E_ab`. -/
def matUnit (a b : Fin n) : Mat := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private theorem eq_sum_unit (X : Mat) : X = ∑ a, ∑ b, X a b • matUnit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Ne.symm ha]
  · simp

/-- A linear map is determined by its values on matrix units. -/
private theorem linearMap_ext_unit {Φ Ψ : Mat →ₗ[ℂ] Mat} (h : ∀ a b, Φ (matUnit a b) = Ψ (matUnit a b)) :
    Φ = Ψ := by
  ext1 X
  rw [eq_sum_unit X]
  simp only [map_sum, map_smul, h]

private theorem mul_unit_apply (K : Mat) (a b i c : Fin n) :
    (K * matUnit a b) i c = if c = b then K i a else 0 := by
  simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
  split_ifs with hc
  · subst hc
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    simp [hc]

private theorem conj_unit_apply (K : Mat) (a b i k : Fin n) :
    (K * matUnit a b * Kᴴ) i k = K i a * star (K k b) := by
  rw [Matrix.mul_apply]
  simp only [mul_unit_apply, Matrix.conjTranspose_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- `Q E_ab = n⁻¹ U_a U_bᴴ`. -/
private theorem Q_unit (a b : Fin n) : D.avgMap (matUnit a b) = (n : ℂ)⁻¹ • (D.U a * (D.U b)ᴴ) := by
  simp only [avgMap, avg_apply]
  congr 1
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [conj_unit_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D.U_swap c i a, D.U_swap c k b]

private theorem nsq_U_mul (a b : Fin n) : ip (D.U a * (D.U b)ᴴ) (D.U a * (D.U b)ᴴ) = n := by
  unfold ip
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show D.U b * (D.U a)ᴴ * (D.U a * (D.U b)ᴴ) = D.U b * ((D.U a)ᴴ * D.U a) * (D.U b)ᴴ by
      simp only [Matrix.mul_assoc],
    D.U_conjTranspose_mul, Matrix.mul_one, D.U_mul_conjTranspose]
  simp

/-- `‖Q E_ab‖² = 1/n` (`B₁ = 1`). -/
private theorem ip_Q_unit (a b : Fin n) : ip (D.avgMap (matUnit a b)) (D.avgMap (matUnit a b)) = (n : ℂ)⁻¹ := by
  rw [Q_unit, ip_smul_left, ip_smul_right, D.nsq_U_mul]
  have : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [this]
  have hn := D.n_ne_zero; field_simp

/-- `Q E_aa = I / n`. -/
private theorem Q_unit_self (a : Fin n) : D.avgMap (matUnit a a) = (n : ℂ)⁻¹ • 1 := by
  rw [Q_unit, D.U_mul_conjTranspose]

private theorem Qs_one : D.avgMapAdj 1 = 1 := by
  have h : ∀ a, adjFam D.U a * 1 * (adjFam D.U a)ᴴ = 1 := by
    intro a
    simp only [adjFam, Matrix.conjTranspose_conjTranspose, Matrix.mul_one]
    exact D.U_conjTranspose_mul a
  rw [avgMapAdj, avg_apply, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ D.n_ne_zero, one_smul]

private theorem T_unit_self (a : Fin n) : D.avgGram (matUnit a a) = (n : ℂ)⁻¹ • 1 := by
  simp only [avgGram, LinearMap.comp_apply, Q_unit_self, map_smul, Qs_one]

/-- `B₂(a,b) = n ⟨E_ab, T² E_ab⟩`. -/
def ytwo (a b : Fin n) : ℂ := (n : ℂ) * ip (matUnit a b) (D.avgGram (D.avgGram (matUnit a b)))

private theorem B2_eq (a b : Fin n) : D.ytwo a b = (n : ℂ) * ip (D.avgGram (matUnit a b)) (D.avgGram (matUnit a b)) := by
  rw [ytwo, ← D.ip_T]

/-- `B₂(a,a) = 1`. -/
private theorem B2_self (a : Fin n) : D.ytwo a a = 1 := by
  rw [B2_eq, T_unit_self, ip_smul_left, ip_smul_right]
  have h1 : ip (1 : Mat) 1 = n := by simp [ip]
  have : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [this, h1]
  have hn := D.n_ne_zero
  field_simp

/-- A positive semidefinite self-adjoint map whose form vanishes at `E`
kills `E`. -/
private theorem eq_zero_of_psd (R : Mat →ₗ[ℂ] Mat) (hsa : ∀ X Y, ip (R X) Y = ip X (R Y))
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
private theorem ip_T_sub (X : Mat) :
    ip X ((D.avgGram - D.avgGram ∘ₗ D.avgGram) X) = ip (D.avgMap X) (D.avgMap X) - ip (D.avgGram X) (D.avgGram X) := by
  rw [LinearMap.sub_apply, ip_sub_right, LinearMap.comp_apply, ← D.ip_T, ← D.ip_T, D.ip_T_left]

private theorem T_eq_Qs_Q (X : Mat) : D.avgGram X = D.avgMapAdj (D.avgMap X) := rfl

private theorem T_sub_selfAdjoint (X Y : Mat) :
    ip ((D.avgGram - D.avgGram ∘ₗ D.avgGram) X) Y = ip X ((D.avgGram - D.avgGram ∘ₗ D.avgGram) Y) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, ip_sub_left, ip_sub_right, LinearMap.comp_apply,
    LinearMap.comp_apply, D.ip_T, D.ip_T, D.ip_T]

private theorem T_sub_psd (X : Mat) : 0 ≤ (ip X ((D.avgGram - D.avgGram ∘ₗ D.avgGram) X)).re := by
  rw [ip_T_sub, ip_self, ip_self, D.T_eq_Qs_Q]
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  linarith [D.nsq_Qs_le (D.avgMap X)]

private theorem T_sub_unit (hB : ∀ a b, D.ytwo a b = 1) (a b : Fin n) :
    ip (matUnit a b) ((D.avgGram - D.avgGram ∘ₗ D.avgGram) (matUnit a b)) = 0 := by
  have h := hB a b
  rw [B2_eq] at h
  have : ip (D.avgGram (matUnit a b)) (D.avgGram (matUnit a b)) = (n : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right h
  rw [ip_T_sub, D.ip_Q_unit, this, sub_self]

/-- **Step 1**: `B₂ = J` makes `T` idempotent. -/
private theorem T_idem_of_B2 (hB : ∀ a b, D.ytwo a b = 1) : D.avgGram ∘ₗ D.avgGram = D.avgGram := by
  refine (linearMap_ext_unit fun a b => ?_).symm
  have := eq_zero_of_psd _ D.T_sub_selfAdjoint D.T_sub_psd (D.T_sub_unit hB a b)
  rw [LinearMap.sub_apply] at this
  exact sub_eq_zero.mp this

/-- **Step 2**: an idempotent `T` equals `Q`. -/
private theorem Q_eq_T (hT : D.avgGram ∘ₗ D.avgGram = D.avgGram) : D.avgMap = D.avgGram := by
  have hTT : ∀ X, D.avgGram (D.avgGram X) = D.avgGram X := fun X => congrArg (· X) hT
  ext1 X
  set Y := D.avgGram X
  set Z := X - D.avgGram X
  have hX : X = Y + Z := by simp [Y, Z]
  have hZ : D.avgGram Z = 0 := by simp [Z, hTT]
  have hY : D.avgGram Y = Y := hTT X
  have hQZ : D.avgMap Z = 0 := by
    apply eq_zero_of_ip_self
    rw [← D.ip_T_left, hZ, ip_zero_left]
  have hQY : D.avgMap Y = Y := by
    have hnorm : nsq (D.avgMap Y) = nsq Y := by
      have h := D.ip_T_left Y Y
      rw [hY, ip_self, ip_self] at h
      exact_mod_cast h.symm
    have hconj := conj_eq_avg_of_nsq_eq D.U D.U_conjTranspose_mul D.order_pos Y hnorm
    have hmul : ∀ a, D.U a * Y = D.avgMap Y * D.U a := by
      intro a
      have := congrArg (fun M : Mat => M * D.U a) (hconj a)
      rw [Matrix.mul_assoc, D.U_conjTranspose_mul, Matrix.mul_one] at this
      exact this
    have hsum : (∑ a, D.U a) * Y = D.avgMap Y * ∑ a, D.U a := by
      rw [Finset.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hmul a
    rw [D.sum_U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at hsum
    exact (smul_right_injective _ D.sliceScale_ne_zero hsum).symm
  rw [hX, map_add, hQZ, hQY, add_zero]

/-- The Choi pairing of a map `Φ` with a matrix `R`. -/
private def cf (R : Mat) (Φ : Mat → Mat) : ℂ :=
  ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
    star (R p.1.1 p.1.2) * Φ (matUnit p.1.2 p.2.2) p.1.1 p.2.1 * R p.2.1 p.2.2

private theorem cf_sum {ι : Type*} [Fintype ι] (R : Mat) (c : ℂ) (f : ι → Mat → Mat) :
    cf R (fun X => c • ∑ m, f m X) = c * ∑ m, cf R (f m) := by
  unfold cf
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The Choi pairing of one conjugation is `|⟨R, K⟩|²`. -/
private theorem cf_single (R K : Mat) : cf R (fun X => K * X * Kᴴ) = ip R K * star (ip R K) := by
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
private theorem cf_conj {ι : Type*} [Fintype ι] (R : Mat) (c : ℂ) (K : ι → Mat) :
    cf R (fun X => c • ∑ m, K m * X * (K m)ᴴ) = c * ∑ m, ip R (K m) * star (ip R (K m)) := by
  rw [cf_sum R c (fun m X => K m * X * (K m)ᴴ)]
  simp only [cf_single]

private theorem Q_Q_apply (X : Mat) : D.avgMap (D.avgMap X) =
    ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • ∑ p : Fin n × Fin n,
      (D.U p.1 * D.U p.2) * X * (D.U p.1 * D.U p.2)ᴴ := by
  simp only [avgMap, avg_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum, smul_smul, Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **The Kraus identity** at `Q² = Q`. -/
private theorem kraus_identity (hQ : ∀ X, D.avgMap (D.avgMap X) = D.avgMap X) (R : Mat) :
    ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) * ∑ p : Fin n × Fin n,
        ip R (D.U p.1 * D.U p.2) * star (ip R (D.U p.1 * D.U p.2)) =
      (n : ℂ)⁻¹ * ∑ c, ip R (D.U c) * star (ip R (D.U c)) := by
  rw [← cf_conj, ← cf_conj]
  congr 1
  funext X
  rw [← D.Q_Q_apply, hQ]
  rfl

private theorem ip_mul_star_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  exact Complex.mul_conj z

/-- **Step 3**: at `Q² = Q` every product `U_a U_b` is orthogonal to
whatever is orthogonal to all `U_c`. -/
private theorem ip_mul_eq_zero (hQ : ∀ X, D.avgMap (D.avgMap X) = D.avgMap X) (R : Mat)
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

private theorem mulVec_ones (b : Fin n) : D.U b *ᵥ (fun _ => 1) = Pi.single b D.sliceScale := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [D.U_row_sum]
  by_cases h : b = i
  · subst h; simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- **Step 4**: `Q² = Q` makes the mixed triangle matrices commute. -/
private theorem commute_of_Q_idem (hQ : ∀ X, D.avgMap (D.avgMap X) = D.avgMap X) (a b : Fin n) :
    Commute (D.U a) (D.U b) := by
  set P := D.U a * D.U b - D.U b * D.U a
  set lam : Fin n → ℂ := fun c => (n : ℂ)⁻¹ * ip (D.U c) P
  set R := P - ∑ c, lam c • D.U c
  have hRU : ∀ d, ip R (D.U d) = 0 := by
    intro d
    rw [ip_conj]
    have : ip (D.U d) R = 0 := by
      simp only [R, ip_sub_right, ip_sum_right, ip_smul_right, D.ip_U_U, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, lam]
      have hn := D.n_ne_zero; field_simp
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
    change D.U a i b * D.sliceScale - D.U b i a * D.sliceScale = 0
    rw [D.U_swap a i b, sub_self]
  have hlam : ∀ c, lam c = 0 := by
    intro c
    have := congrFun hPη c
    rw [hP, Matrix.sum_mulVec] at this
    simp only [Matrix.smul_mulVec, mulVec_ones, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right D.sliceScale_ne_zero
  have : P = 0 := by
    rw [hP]
    simp [hlam]
  exact sub_eq_zero.mp this

/-- **The basis test is forced by `B₂ = J`**. -/
private theorem commute_of_B2 (hB : ∀ a b, D.ytwo a b = 1) (a b : Fin n) : Commute (D.U a) (D.U b) := by
  have hT := D.T_idem_of_B2 hB
  have hQT := D.Q_eq_T hT
  apply D.commute_of_Q_idem _ a b
  intro X
  rw [hQT]
  exact congrArg (· X) hT


/-- **Lemma 16.6(a)**, for any family of slices: `𝒯(e_a e_{a'}^*) = (1/m) S_a S_{a'}^*`, so that
`‖𝒯(e_a e_{a'}^*)‖² = 1/m`, and the matrix `Y₂` has positive entries and unit diagonal. -/
theorem dual_a :
    (∀ a b, D.avgMap (matUnit a b) = (n : ℂ)⁻¹ • (D.U a * (D.U b)ᴴ)) ∧
    (∀ a b, ip (D.avgMap (matUnit a b)) (D.avgMap (matUnit a b)) = (n : ℂ)⁻¹) ∧
    (∀ a b, ∃ r : ℝ, 0 < r ∧ D.ytwo a b = r) ∧ (∀ a, D.ytwo a a = 1) := by
  refine ⟨D.Q_unit, D.ip_Q_unit, fun a b => ?_, D.B2_self⟩
  refine ⟨(n : ℝ) * nsq (D.avgGram (matUnit a b)), ?_, ?_⟩
  · refine mul_pos (by exact_mod_cast D.order_pos) ?_
    have hne : D.avgGram (matUnit a b) ≠ 0 := by
      intro h0
      have := D.ip_T_left (matUnit a b) (matUnit a b)
      rw [h0, ip_zero_left, D.ip_Q_unit] at this
      exact inv_ne_zero D.n_ne_zero this.symm
    rcases (nsq_nonneg (D.avgGram (matUnit a b))).lt_or_eq with h | h
    · exact h
    · exact absurd ((nsq_eq_zero_iff _).mp h.symm) hne
  · rw [D.B2_eq, ip_self]
    push_cast
    ring

/-- **Lemma 16.6(b)**, for any family of slices: if `𝒯` is idempotent, the matrices `S_a` commute; and
`𝒯` is idempotent if `Y₂ = J`. -/
theorem dual_b :
    ((∀ X, D.avgMap (D.avgMap X) = D.avgMap X) → ∀ a b, Commute (D.U a) (D.U b)) ∧
    ((∀ a b, D.ytwo a b = 1) → ∀ X, D.avgMap (D.avgMap X) = D.avgMap X) := by
  refine ⟨fun hQ a b => D.commute_of_Q_idem hQ a b, fun hB X => ?_⟩
  have hT := D.T_idem_of_B2 hB
  have hQT := D.Q_eq_T hT
  rw [hQT]
  exact congrArg (· X) hT

end SliceFamily

open SymPlGH.Paper.StarTriangle in
/-- **The slices of `H` form a family of slices** (Lemma 16.3): for a symmetric complex Hadamard
matrix of order `m ≥ 1` with unit diagonal and entries of absolute value one, the printed slices
`S_a` are unitary, sum to `√m I` and satisfy the base symmetry. -/
def sliceFamilyOf {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (hm0 : 0 < m) (symm : ∀ a b, H a b = H b a)
    (diag : ∀ a, H a a = 1) (unit : ∀ a b, ‖H a b‖ = 1)
    (had : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) : SliceFamily m where
  U := slice H
  order_pos := hm0
  unitary a := (slice_unitary unit had hm0 a).1
  swap a i b := by
    simp only [slice, Matrix.of_apply, symm a b]
    ring
  sum := sum_slices symm diag had hm0

end SymPlGH.Paper.Faces
