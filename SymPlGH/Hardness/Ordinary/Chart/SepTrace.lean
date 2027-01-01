module

public import SymPlGH.Hardness.Ordinary.Chart.SepHidden
public import SymPlGH.Hardness.Ordinary.Chart.OffDiagonal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace comparison of the separation step

See Lemma 35.8. If the word sum with the
support indicator of the pump on the middle edge is scalar
(`wordSum_supp_scalar` as hypothesis), its diagonal entries give, for every
outer pair `(i, j)` and payload `X`, one common value; summed over `X` this is
`Σ_{Y, y''} g_ij(Y, Y'') g_kj(Y, Y'')` with `Y'' = (Y.1, y'')`, `k = j *_i j` and
the squared-column Gram `g_ij(Y, Y'') = Σ_X C_ij(X, Y)^2 conj C_ij(X, Y'')^2`. At
a diagonal pair every term is `n^2` (Lemma 35.2: `C_ii = V_i ⊗ W(i)^{⊗e}`);
since `|g| ≤ n`, every term is `n^2` at every pair, so `|g_ij(Y, Y'')| = n`
and the squared columns `Y, Y''` of `C_ij` are proportional
(`columnSeparation_of_scalar`). With the identity on the middle edge the word
sum is `h^6 n^2` times the identity (`wordSum_one`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.GHStatement
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- A finite family of complex numbers of modulus at most one summing to its
number of terms is constant one. -/
theorem eq_one_of_sum_eq_card {ι : Type} (s : Finset ι) (w : ι → ℂ) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1)
    (hsum : ∑ x ∈ s, w x = ∑ _x ∈ s, (1 : ℂ)) : ∀ x ∈ s, w x = 1 := by
  have hre : ∑ x ∈ s, (1 - (w x).re) = 0 := by
    have := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.one_re] at this
    rw [Finset.sum_sub_distrib, this, sub_self]
  have hle : ∀ x ∈ s, (w x).re ≤ 1 := fun x hx => (Complex.re_le_norm _).trans (hw x hx)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => sub_nonneg.mpr (hle x hx))).mp hre
  intro x hx
  have hr : (w x).re = 1 := by linarith [h1 x hx]
  have hn : Complex.normSq (w x) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hw x hx, norm_nonneg (w x)]
  rw [Complex.normSq_apply, hr] at hn
  have hi : (w x).im = 0 := by nlinarith [mul_self_nonneg (w x).im]
  exact Complex.ext (by simp [hr]) (by simp [hi])

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- Every entry of the middle matrices has unit modulus. -/
theorem c_unimod (i j : Fin H.h) (Y Z : Fin H.s × Cube H.e) :
    H.C i j Y Z * star (H.C i j Y Z) = 1 := by
  rw [_root_.mul_comm]; exact H.C_unimodular i j Y Z

/-- The rows of each middle matrix are orthogonal with squared norm `s 2 ^ e`. -/
theorem c_rowOrth (i j : Fin H.h) (Y Y' : Fin H.s × Cube H.e) :
    ∑ Z, H.C i j Y Z * star (H.C i j Y' Z) = if Y = Y' then ((H.s * 2 ^ H.e : ℕ) : ℂ) else 0 := by
  have := congrFun (congrFun (H.C_hadamard i j) Y) Y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at this
  rw [this]
  split_ifs <;> simp

/-- The middle matrices satisfy `C_ji(Z, Y) = C_ij(Y, Z)`. -/
theorem c_swap (i j : Fin H.h) (Y Z : Fin H.s × Cube H.e) : H.C j i Z Y = H.C i j Y Z := by
  rw [H.C_transpose i j]; rfl

/-- Every middle matrix entry has norm one. -/
theorem norm_C (i j : Fin H.h) (Y Z : Fin H.s × Cube H.e) : ‖H.C i j Y Z‖ = 1 := by
  have h := H.C_unimodular i j Y Z
  rw [Complex.star_def, Complex.conj_mul'] at h
  have : (‖H.C i j Y Z‖ ^ 2 : ℝ) = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (H.C i j Y Z)]

/-- The squared-column Gram `g_ij(Y, Y'') = Σ_X C_ij(X, Y)^2 conj C_ij(X, Y'')^2`. -/
def gram (i j : Fin H.h) (Y Y' : Fin H.s × Cube H.e) : ℂ :=
  ∑ Z, H.C i j Z Y ^ 2 * star (H.C i j Z Y') ^ 2

/-- Every Gram entry of the middle matrices has norm at most `s 2 ^ e`. -/
theorem norm_gram_le (i j : Fin H.h) (Y Y' : Fin H.s × Cube H.e) :
    ‖H.gram i j Y Y'‖ ≤ (H.s * 2 ^ H.e : ℕ) := by
  unfold gram
  refine (norm_sum_le _ _).trans ?_
  have : ∀ Z, ‖H.C i j Z Y ^ 2 * star (H.C i j Z Y') ^ 2‖ = 1 := fun Z => by
    rw [norm_mul, norm_pow, norm_pow, norm_star, H.norm_C, H.norm_C]; simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_pi, nsmul_eq_mul]
  simp [Finset.prod_const, ZMod.card]

/-- The support indicator of the pump on payloads. -/
def supp (_ : Fin H.h) : Matrix (Fin H.s × Cube H.e) (Fin H.s × Cube H.e) ℂ :=
  fun Y'' Y => if Y''.1 = Y.1 then 1 else 0

/-- The diagonal entry of the coefficient at outer pair `(i, j)` and payload `X`. -/
def fcoef (i j : Fin H.h) (Z : Fin H.s × Cube H.e) : ℂ :=
  ∑ Y, H.C i j Z Y * star (H.C i j Z Y) * H.C i j Z Y ^ 2 * H.innerZ H.supp i j Z Z Y

/-- The sum over payloads of the fusion coefficients at `i, j` is the sum over `Y` and cube points
    `y` of `gram i j Y (Y₁, y) · gram (i j j) j Y (Y₁, y)`. -/
theorem sum_fcoef (i j : Fin H.h) :
    ∑ Z, H.fcoef i j Z = ∑ Y, ∑ y : Cube H.e,
      H.gram i j Y (Y.1, y) * H.gram (H.mul i j j) j Y (Y.1, y) := by
  have hs : ∀ (Y : Fin H.s × Cube H.e) (G : Fin H.s × Cube H.e → ℂ),
      ∑ Y'', H.supp j Y'' Y * G Y'' = ∑ y, G (Y.1, y) := by
    intro Y G
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single Y.1]
    · simp [supp]
    · intro r _ hr; simp [supp, hr]
    · simp
  have hin : ∀ Z Y, H.innerZ H.supp i j Z Z Y = ∑ W, ∑ y : Cube H.e,
      H.C (H.mul i j j) j W Y ^ 2 * star (H.C (H.mul i j j) j W (Y.1, y)) ^ 2 *
        star (H.C i j Z (Y.1, y)) ^ 2 := by
    intro Z Y
    unfold innerZ
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [← H.c_swap i (H.mul i j j) Z W]
    have e : ∀ Y'', H.supp j Y'' Y * star (H.C (H.mul i j j) j W Y'') ^ 2 *
        star (H.C i j Z Y'') ^ 2 =
        H.supp j Y'' Y * (star (H.C (H.mul i j j) j W Y'') ^ 2 * star (H.C i j Z Y'') ^ 2) :=
      fun _ => by ring
    simp_rw [e]
    rw [hs Y (fun Y'' => star (H.C (H.mul i j j) j W Y'') ^ 2 * star (H.C i j Z Y'') ^ 2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := H.c_unimod (H.mul i j j) i W Z
    linear_combination (H.C (H.mul i j j) j W Y ^ 2 * star (H.C (H.mul i j j) j W (Y.1, y)) ^ 2 *
      star (H.C i j Z (Y.1, y)) ^ 2) * this
  unfold fcoef gram
  simp_rw [hin, H.c_unimod, one_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  calc _ = ∑ Z, ∑ y : Cube H.e, ∑ W, H.C i j Z Y ^ 2 * (H.C (H.mul i j j) j W Y ^ 2 *
          star (H.C (H.mul i j j) j W (Y.1, y)) ^ 2 * star (H.C i j Z (Y.1, y)) ^ 2) :=
        Finset.sum_congr rfl fun Z _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun W _ => ?_
        ring

/-- The number of payloads is `s 2 ^ e`. -/
theorem sum_one_pay : ∑ _Z : Fin H.s × Cube H.e, (1 : ℂ) = ((H.s * 2 ^ H.e : ℕ) : ℂ) := by
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, ZMod.card]

/-- The number of payloads is positive. -/
theorem n_pos : (0 : ℝ) < ((H.s * 2 ^ H.e : ℕ) : ℝ) := by
  have := H.s_pos; positivity

/-- Each character table satisfies `Uᴴ U = h I`. -/
theorem u_conjT_mul (i : Fin H.h) : (H.U i)ᴴ * H.U i = (H.h : ℂ) • 1 := by
  have hh : (H.h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.two_le_h; omega)
  have h1 : H.U i * (((H.h : ℂ))⁻¹ • (H.U i)ᴴ) = 1 := by
    rw [Matrix.mul_smul, H.U_orth, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have := congrArg (fun A => (H.h : ℂ) • A) h2
  simp only [smul_smul, mul_inv_cancel₀ hh, one_smul] at this
  exact this

/-- **Fourier inversion** in the hidden label. -/
theorem fourier (i : Fin H.h) (F : Fin H.h → ℂ) (c : ℂ)
    (hF : ∀ a a', ∑ j, H.U i a j * star (H.U i a' j) * F j = if a = a' then c else 0) (j : Fin H.h) :
    F j * H.h = c := by
  have hh : (H.h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.two_le_h; omega)
  have hM : H.U i * Matrix.diagonal F * (H.U i)ᴴ = c • 1 := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    convert hF a a' using 1
    · exact Finset.sum_congr rfl fun t _ => by ring
    · split_ifs <;> ring
  have h2 : (H.U i)ᴴ * (H.U i * Matrix.diagonal F * (H.U i)ᴴ) * H.U i =
      (H.h : ℂ) • ((H.h : ℂ) • Matrix.diagonal F) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.u_conjT_mul, Matrix.mul_assoc, H.u_conjT_mul]
    simp [smul_smul]
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, H.u_conjT_mul, smul_smul] at h2
  have := congrFun (congrFun h2 j) j
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, ite_true,
    smul_eq_mul] at this
  have : (H.h : ℂ) * (F j * H.h - c) = 0 := by linear_combination -this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh)

/-- If the word sum is scalar, every fusion coefficient times `h ^ 6` is that scalar. -/
theorem fcoef_mul_of_scalar (c : ℂ) (hW : ∀ u u', H.wordSum H.supp u u' = if u = u' then c else 0)
    (i j : Fin H.h) (Z : Fin H.s × Cube H.e) : H.fcoef i j Z * ((H.h : ℂ) ^ 5 * H.h) = c := by
  have := H.fourier i (fun j => (H.h : ℂ) ^ 5 * H.fcoef i j Z) c (fun a a' => by
    have h1 := hW (i, Z, a) (i, Z, a')
    rw [H.wordSum_eq] at h1
    simp only [ite_true] at h1
    rw [Finset.mul_sum] at h1
    convert h1 using 1
    · exact Finset.sum_congr rfl fun t _ => by simp only [fcoef]; ring
    · by_cases ha : a = a'
      · simp [ha]
      · simp [ha])
  rw [← this j]; ring

/-- The conjugate of a middle matrix entry is its inverse. -/
theorem C_inv (i j : Fin H.h) (Y Z : Fin H.s × Cube H.e) : star (H.C i j Y Z) = (H.C i j Y Z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (H.C_unimodular i j Y Z)

/-- Every middle matrix entry is nonzero. -/
theorem c_ne_zero' (i j : Fin H.h) (Y Z : Fin H.s × Cube H.e) : H.C i j Y Z ≠ 0 := fun h0 => by
  have := H.C_unimodular i j Y Z; rw [h0] at this; simp at this

/-- A squared-column Gram of full modulus forces proportional squared columns. -/
theorem sep_of_norm_gram (i j : Fin H.h) (Y Y' : Fin H.s × Cube H.e)
    (hg : ‖H.gram i j Y Y'‖ = (H.s * 2 ^ H.e : ℕ)) (Z Z' : Fin H.s × Cube H.e) :
    (H.C i j Z Y * H.C i j Z' Y') ^ 2 = (H.C i j Z Y' * H.C i j Z' Y) ^ 2 := by
  set n : ℝ := ((H.s * 2 ^ H.e : ℕ) : ℝ)
  have hn : 0 < n := H.n_pos
  set G := H.gram i j Y Y'
  have hG0 : G ≠ 0 := fun h0 => by rw [h0, norm_zero] at hg; exact hn.ne' (by rw [hg])
  set t : ℂ := star G / (n : ℂ)
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have ht : ‖t‖ = 1 := by
    simp only [t, norm_div, norm_star, hg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
    exact div_self hn.ne'
  set v : Fin H.s × Cube H.e → ℂ := fun W => H.C i j W Y ^ 2 * star (H.C i j W Y') ^ 2
  have hv : ∀ W, ‖t * v W‖ = 1 := fun W => by
    simp only [v, norm_mul, norm_pow, norm_star, H.norm_C, ht]; simp
  have hsum : ∑ W, t * v W = ∑ _W : Fin H.s × Cube H.e, (1 : ℂ) := by
    rw [← Finset.mul_sum, H.sum_one_pay]
    change star G / (n : ℂ) * G = _
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', hg]
    simp only [n]
    field_simp
    push_cast; ring
  have h1 := eq_one_of_sum_eq_card Finset.univ (fun W => t * v W) (fun W _ => (hv W).le) hsum
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, norm_zero] at ht; exact zero_ne_one ht
  have hvv : v Z = v Z' := mul_left_cancel₀ ht0 ((h1 Z (Finset.mem_univ _)).trans
    (h1 Z' (Finset.mem_univ _)).symm)
  simp only [v, H.C_inv] at hvv
  have a1 := H.c_ne_zero' i j Z Y'
  have a2 := H.c_ne_zero' i j Z' Y'
  field_simp at hvv
  linear_combination hvv

end HiddenLaw

/-- `(i ^ n) ^ 2 = (-1) ^ n`. -/
theorem i_pow_sq (n : ℕ) : (Complex.I ^ n) ^ 2 = (-1 : ℂ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]

/-- `(-1) ^ |x + y| = (-1) ^ |x| (-1) ^ |y|`. -/
theorem neg_one_pow_hamming_add {e : ℕ} (x y : Cube e) :
    (-1 : ℂ) ^ hamming (x + y) = (-1 : ℂ) ^ hamming x * (-1 : ℂ) ^ hamming y := by
  have h := congrArg (· ^ 2) (i_pow_hamming_mul_walsh x y)
  simp only [mul_pow, i_pow_sq] at h
  rw [← h, sq, walsh_mul_self, mul_one]

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- The square of a diagonal middle entry is the squared residual factor times the cube signs. -/
theorem c_diag_sq (i : Fin D.h) (Z Y : Fin D.s × Cube D.e) :
    D.C i i Z Y ^ 2 = D.V i Z.1 Y.1 ^ 2 * ((-1 : ℂ) ^ hamming Z.2 * (-1 : ℂ) ^ hamming Y.2) := by
  rw [D.diag, mul_pow, i_pow_sq, neg_one_pow_hamming_add]

/-- At a diagonal pair every term of the trace is `n^2` Lemma 35.8. -/
theorem gram_diag (i : Fin D.h) (Y : Fin D.s × Cube D.e) (y : Cube D.e) :
    D.gram i i Y (Y.1, y) * D.gram (D.mul i i i) i Y (Y.1, y) =
      ((D.s * 2 ^ D.e : ℕ) : ℂ) ^ 2 := by
  rw [D.mul_one i i]
  have hg : D.gram i i Y (Y.1, y) =
      ((D.s * 2 ^ D.e : ℕ) : ℂ) * ((-1 : ℂ) ^ hamming Y.2 * (-1 : ℂ) ^ hamming y) := by
    unfold HiddenLaw.gram
    have e : ∀ Z, D.C i i Z Y ^ 2 * star (D.C i i Z (Y.1, y)) ^ 2 =
        (-1 : ℂ) ^ hamming Y.2 * (-1 : ℂ) ^ hamming y := by
      intro Z
      have hV := D.V_unimodular i Z.1 Y.1
      have hs : ∀ m : ℕ, star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := fun m => by simp
      have hz : ((-1 : ℂ) ^ hamming Z.2) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [← star_pow, D.c_diag_sq, D.c_diag_sq]
      simp only [star_mul', star_pow, hs]
      linear_combination ((-1 : ℂ) ^ hamming Y.2 * (-1 : ℂ) ^ hamming y) *
        ((star (D.V i Z.1 Y.1) * D.V i Z.1 Y.1 + 1) * ((-1 : ℂ) ^ hamming Z.2) ^ 2 * hV + hz)
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [hg]
  have h1 : ((-1 : ℂ) ^ hamming Y.2) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h2 : ((-1 : ℂ) ^ hamming y) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination ((D.s * 2 ^ D.e : ℕ) : ℂ) ^ 2 * ((-1 : ℂ) ^ hamming y) ^ 2 * h1 +
    ((D.s * 2 ^ D.e : ℕ) : ℂ) ^ 2 * h2

/-- **(Lemma 35.8)**: if the word sum with the support indicator on the middle
edge is scalar, the middle blocks are separated. -/
theorem columnSeparation_of_scalar (c : ℂ)
    (hW : ∀ u u', D.wordSum D.supp u u' = if u = u' then c else 0) : ColumnSeparation D := by
  have hh : ((D.h : ℂ) ^ 5 * D.h) ≠ 0 := by
    have : (D.h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.two_le_h; omega)
    exact mul_ne_zero (pow_ne_zero _ this) this
  have hf : ∀ i j Z, D.fcoef i j Z = D.fcoef i i Z := fun i j Z =>
    mul_right_cancel₀ hh ((D.fcoef_mul_of_scalar c hW i j Z).trans
      (D.fcoef_mul_of_scalar c hW i i Z).symm)
  set n : ℕ := D.s * 2 ^ D.e
  have hn : (0 : ℝ) < n := D.n_pos
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  intro i j Z Z' r y y'
  -- every term of the trace at `(i, j)` is `n^2`
  have htr : ∑ p : (Fin D.s × Cube D.e) × Cube D.e,
      D.gram i j p.1 (p.1.1, p.2) * D.gram (D.mul i j j) j p.1 (p.1.1, p.2) / (n : ℂ) ^ 2 =
        ∑ _p : (Fin D.s × Cube D.e) × Cube D.e, (1 : ℂ) := by
    have e1 : ∑ Y : Fin D.s × Cube D.e, ∑ y : Cube D.e,
        D.gram i j Y (Y.1, y) * D.gram (D.mul i j j) j Y (Y.1, y) =
          ∑ Y : Fin D.s × Cube D.e, ∑ _y : Cube D.e, (n : ℂ) ^ 2 := by
      rw [← D.sum_fcoef, Finset.sum_congr rfl fun Z _ => hf i j Z, D.sum_fcoef]
      exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun y _ => D.gram_diag i Y y
    rw [← Finset.sum_div, Fintype.sum_prod_type (f := fun p : (Fin D.s × Cube D.e) × Cube D.e =>
      D.gram i j p.1 (p.1.1, p.2) * D.gram (D.mul i j j) j p.1 (p.1.1, p.2)), e1,
      Fintype.sum_prod_type (f := fun _ : (Fin D.s × Cube D.e) × Cube D.e => (1 : ℂ))]
    simp_rw [Finset.sum_div, div_self (pow_ne_zero 2 hnC)]
  have hle : ∀ p ∈ (Finset.univ : Finset ((Fin D.s × Cube D.e) × Cube D.e)),
      ‖D.gram i j p.1 (p.1.1, p.2) * D.gram (D.mul i j j) j p.1 (p.1.1, p.2) / (n : ℂ) ^ 2‖ ≤ 1 := by
    intro p _
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_one (by positivity)]
    rw [sq]
    exact mul_le_mul (D.norm_gram_le _ _ _ _) (D.norm_gram_le _ _ _ _) (norm_nonneg _)
      (by positivity)
  have h1 := eq_one_of_sum_eq_card _ _ hle htr ((r, y), y') (Finset.mem_univ _)
  -- hence the Gram of the columns `(r, y), (r, y')` of `C_ij` has full modulus
  have hprod : ‖D.gram i j (r, y) (r, y')‖ * ‖D.gram (D.mul i j j) j (r, y) (r, y')‖ =
      (n : ℝ) ^ 2 := by
    rw [div_eq_one_iff_eq (pow_ne_zero _ hnC)] at h1
    have := congrArg norm h1
    rw [norm_mul, norm_pow, Complex.norm_natCast] at this
    exact this
  have hg : ‖D.gram i j (r, y) (r, y')‖ = n := by
    have b1 := D.norm_gram_le i j (r, y) (r, y')
    have b2 := D.norm_gram_le (D.mul i j j) j (r, y) (r, y')
    have h0 := norm_nonneg (D.gram i j (r, y) (r, y'))
    have h0' := norm_nonneg (D.gram (D.mul i j j) j (r, y) (r, y'))
    nlinarith
  exact D.sep_of_norm_gram i j (r, y) (r, y') hg Z Z'

end DiagonalHiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
