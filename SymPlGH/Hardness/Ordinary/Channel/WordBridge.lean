module

public import SymPlGH.Hardness.Ordinary.Channel.Word
public import SymPlGH.Evaluation.Parity.BTwoNet

/-!
# The word of the positive path is `B₂`

See Section 33. For a normalized
symmetric complex Hadamard matrix with unit diagonal (`TriangleData`), the
slices of Section 33 are `S_c = √n U_c` (`slice_eq_smul`), `T² X =
n⁻⁴ ∑_{c,d,e,f} K X Kᴴ` with `K = U_cᴴ U_d U_eᴴ U_f`, and therefore the Gram
form `bTwo` of the positive path is
`B₂(a, b) = n ⟨E_ab, T² E_ab⟩` (`bTwo_eq_B2`). Consequently `bTwo` is a
positive real number with unit diagonal (`bTwo_pos`, `bTwo_self`), and it is
identically one exactly when the triangle slices commute
(`commute_of_bTwo`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Parity.Channel
open SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

namespace TriangleBridge

variable {n : ℕ} (D : TriangleData n)

/-- The scale of the triangle data is real. -/
theorem scale_star : star D.scale = D.scale := D.scale_real

/-- Each triangle slice is the scale times the corresponding unitary. -/
theorem slice_eq_smul (c : Fin n) : slice D.H c = D.scale • D.U c := by
  ext a b
  simp only [slice_apply, D.diagonal_one, TriangleData.U, triangleSlice, Matrix.smul_apply,
    smul_eq_mul, one_mul]
  field_simp [D.scale_ne_zero]

/-- Each Kraus word is the fourth power of the scale times the product of unitaries. -/
theorem kraus_eq (c d e f : Fin n) :
    kraus D.H c d e f = D.scale ^ 4 • ((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) := by
  simp only [kraus, slice_eq_smul, Matrix.conjTranspose_smul, scale_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  ring_nf

/-- `T X = n⁻² ∑_{c,d} (U_cᴴ U_d) X (U_cᴴ U_d)ᴴ`. -/
theorem T_apply (X : Matrix (Fin n) (Fin n) ℂ) :
    D.T X = ((n : ℂ)⁻¹ ^ 2) • ∑ c, ∑ d, ((D.U c)ᴴ * D.U d) * X * ((D.U c)ᴴ * D.U d)ᴴ := by
  simp only [TriangleData.T, TriangleData.Q, TriangleData.Qs, LinearMap.comp_apply, avg_apply,
    adjFam, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, smul_smul, Finset.smul_sum, Matrix.conjTranspose_mul]
  rw [sq]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.mul_assoc]

/-- The square of the triangle channel is the averaged conjugation by all Kraus words. -/
theorem tT_apply (X : Matrix (Fin n) (Fin n) ℂ) :
    D.T (D.T X) = ((n : ℂ)⁻¹ ^ 4) • ∑ c, ∑ d, ∑ e, ∑ f,
      ((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) * X * ((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f)ᴴ := by
  rw [T_apply, T_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, smul_smul,
    Finset.smul_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  refine congr_arg₂ (· • ·) ?_ ?_
  · ring
  · simp only [Matrix.mul_assoc]

/-- The fourth power of the scale has squared modulus `n ^ 4`. -/
theorem scale_pow_eight : D.scale ^ 4 * star (D.scale ^ 4) = (n : ℂ) ^ 4 := by
  rw [star_pow, scale_star, ← pow_add, show 4 + 4 = 2 * 4 by rfl, pow_mul, D.scale_sq]

/-- **The Gram form of the positive path is `B₂`.** -/
theorem bTwo_eq_B2 (a b : Fin n) : bTwo D.H a b = D.B2 a b := by
  rw [TriangleData.B2, TriangleData.ip_unit, tT_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, TriangleData.conj_unit_apply]
  simp only [bTwo, bWord, kraus_eq, Matrix.smul_apply, smul_eq_mul, star_mul', Fintype.card_fin]
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have e8 := scale_pow_eight D
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  calc (n : ℂ)⁻¹ ^ 7 * (D.scale ^ 4 * ((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) a a *
        (star (D.scale ^ 4) * star (((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) b b)))
      = (n : ℂ)⁻¹ ^ 7 * (D.scale ^ 4 * star (D.scale ^ 4)) *
        (((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) a a *
          star (((D.U c)ᴴ * D.U d * (D.U e)ᴴ * D.U f) b b)) := by ring
    _ = _ := by
      rw [e8]
      field_simp

/-- The positive path `B₂` has unit diagonal. -/
theorem bTwo_self (a : Fin n) : bTwo D.H a a = 1 := by
  rw [bTwo_eq_B2]; exact D.B2_self a

/-- Every entry of the positive path `B₂` is a positive real number. -/
theorem bTwo_pos (a b : Fin n) : ∃ r : ℝ, 0 < r ∧ bTwo D.H a b = r := by
  rw [bTwo_eq_B2]; exact D.B2_pos a b

/-- **`B₂ ≡ 1` forces the triangle slices to commute** (Theorem 33.4 with
`TriangleData.commute_of_B2`). -/
theorem commute_of_bTwo (h : ∀ a b, bTwo D.H a b = 1) (a b : Fin n) :
    Commute (D.U a) (D.U b) :=
  D.commute_of_B2 (fun x y => by rw [← bTwo_eq_B2]; exact h x y) a b

end TriangleBridge

/-! ### The positive path at any finite index set -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The triangle data of `H` read through `e : Fin n ≃ ι`. -/
def triangleDataOf (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
    {n : ℕ} (e : Fin n ≃ ι) (hn : 0 < n) : TriangleData n where
  H := H.submatrix e e
  scale := (Real.sqrt n : ℂ)
  order_pos := hn
  scale_sq := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  scale_real := by simp
  symmetric := fun a b => hsym _ _
  diagonal_one := fun a => hdiag _
  row_hadamard := by
    have h := hH.mul_conjTranspose
    ext a b
    have := congrFun (congrFun h (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this ⊢
    rw [← e.sum_comp] at this
    rw [this, Fintype.card_congr e.symm, Fintype.card_fin]
    by_cases h : a = b
    · simp [h]
    · simp [h, e.injective.eq_iff]
  entry_unit := fun a b => Unitary.mul_star_self_of_mem (hH.apply_mem _ _)

/-- The positive path of a normalized symmetric Hadamard matrix agrees with that of its triangle
    data. -/
theorem bTwo_eq_triangle (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    (hdiag : ∀ i, H i i = 1) {n : ℕ} (e : Fin n ≃ ι) (hn : 0 < n) (a b : ι) :
    bTwo H a b = bTwo (triangleDataOf hH hsym hdiag e hn).H (e.symm a) (e.symm b) := by
  change bTwo H a b = bTwo (H.submatrix e e) (e.symm a) (e.symm b)
  rw [bTwo_submatrix]; simp

variable (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
include hH hsym hdiag

/-- `B₂` has unit diagonal. -/
theorem bTwo_self_general (a : ι) : bTwo H a a = 1 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [bTwo_eq_triangle hH hsym hdiag (Fintype.equivFin ι).symm hn]
  exact TriangleBridge.bTwo_self _ _

/-- `B₂` is a positive real number. -/
theorem bTwo_pos_general (a b : ι) : ∃ r : ℝ, 0 < r ∧ bTwo H a b = r := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [bTwo_eq_triangle hH hsym hdiag (Fintype.equivFin ι).symm hn]
  exact TriangleBridge.bTwo_pos _ _ _

/-- Every entry of `B₂` is real. -/
theorem bTwo_re (a b : ι) : (((bTwo H a b).re : ℝ) : ℂ) = bTwo H a b := by
  obtain ⟨r, -, h⟩ := bTwo_pos_general hH hsym hdiag a b
  rw [h, Complex.ofReal_re]

end General

/-- A triple sum may be taken with the last index outermost. -/
theorem sum_swap3 {α γ : Type*} [Fintype α] [Fintype γ] (F : α → α → γ → ℂ) :
    ∑ a, ∑ b, ∑ k, F a b k = ∑ k, ∑ a, ∑ b, F a b k := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

/-- **`B₂` is positive semidefinite**: its real quadratic form is a sum of squared
moduli over the Kraus operators. -/
theorem bTwo_quad_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (v : ι → ℝ) : 0 ≤ (∑ a, ∑ b, (v a : ℂ) * bTwo H a b * v b).re := by
  set z : ι → ι → ι → ι → ℂ := fun c d e f => ∑ a, (v a : ℂ) * kraus H c d e f a a
  have key : ∑ a, ∑ b, (v a : ℂ) * bTwo H a b * v b =
      ((Fintype.card ι : ℂ)⁻¹ ^ 7) * ∑ c, ∑ d, ∑ e, ∑ f, z c d e f * star (z c d e f) := by
    have zz : ∀ c d e f, z c d e f * star (z c d e f) =
        ∑ a, ∑ b, (v a : ℂ) * (kraus H c d e f a a * star (kraus H c d e f b b)) * v b := by
      intro c d e f
      simp only [z, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [zz, bTwo, bWord, Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_swap3]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [sum_swap3]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_swap3]; refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [key]
  have hz : ∀ c d e f, z c d e f * star (z c d e f) = ((Complex.normSq (z c d e f) : ℝ) : ℂ) := by
    intro c d e f; rw [Complex.star_def, Complex.mul_conj]
  simp only [hz]
  rw [show ((Fintype.card ι : ℂ)⁻¹ ^ 7) = (((Fintype.card ι : ℝ)⁻¹ ^ 7 : ℝ) : ℂ) by push_cast; rfl]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

end SymPlGH.Hardness.Ordinary.Channel
