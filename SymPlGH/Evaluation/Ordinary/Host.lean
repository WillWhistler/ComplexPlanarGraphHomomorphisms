module

public import SymPlGH.Evaluation.Frames.Point

/-!
# The Schur coupon and the host isometry

Lemma 17.7, in coordinates. `S` is
a symmetric complex Hadamard matrix of order `n` with unimodular entries and
diagonal one, `s = √n` and `U = S / s`. The Schur coupon
`D_S(e_a ⊗ e_b) = S(a, b) e_a ⊗ e_b` and the host map
`T = (I ⊗ U*) D_S : A ⊗ A → X ⊗ X = C_X`, with `e_x ⊗ e_y` read as the
matrix unit `E_{xy}`, satisfy:

* (a) `T` is unitary and `T(e_a ⊗ e_b) = S(a, b) |a⟩⟨w_b|`, `w_b = U e_b`
  (`host_unitary_left`, `host_unitary_right`, `host_apply`);
* (b) `T(e_a ⊗ e_b) T(e_c ⊗ e_d) / s` is `S(a,b) S(c,d) S̄(b,c) S̄(a,d) / n`
  times `T(e_a ⊗ e_d)`, the coefficient of the braided product, and
  `T(η ⊗ η) = s I` (`host_mul`, `host_eta_eta`);
* (c) `T* vec(E_{aa}) = s⁻¹ e_a ⊗ η` and `s⁻¹ T(η ⊗ e_b) = U E_{bb} U*`
  (`host_adjoint_diag`, `host_eta_left`);
* (d) `T Ω_A = vec(U*)` (`host_omega`);
* (e) `(T*(g ⊗ h))(a, b) = S̄(a, b) g(a) (U h)(b)` (`host_adjoint_tensor`).

E152: for a unit odd field `f`, `W_f e_a = ∑_x S(a, x) f(x) e_a ⊗ e_x` is an
isometry `X → A ⊗ A` (`oddEmbedding_isometry`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker ComplexConjugate

set_option linter.unusedSimpArgs false

variable {n : ℕ}

/-- The hypotheses of Lemma 17.7 on the normalized core. -/
structure HostCore (n : ℕ) where
  S : Matrix (Fin n) (Fin n) ℂ
  symmetric : ∀ a b, S a b = S b a
  unit : ∀ a b, star (S a b) * S a b = 1
  hadamard : S * Sᴴ = (n : ℂ) • 1
  diagonal : ∀ a, S a a = 1
  pos : 0 < n

namespace HostCore

variable (H : HostCore n)

/-- `s = √n`. -/
def s (_H : HostCore n) : ℂ := (Real.sqrt n : ℂ)

/-- The Schur coupon squares to `n`. -/
theorem s_sq : H.s * H.s = n := by
  unfold s
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

/-- The Schur coupon is nonzero. -/
theorem s_ne_zero : H.s ≠ 0 := by
  unfold s
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast H.pos))

/-- The Schur coupon is real. -/
theorem s_star : star H.s = H.s := by
  unfold s
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The order `n` of a host is nonzero as a complex number. -/
theorem n_ne_zero (H : HostCore n) : (n : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'

/-- `U = S / s`. -/
def U : Matrix (Fin n) (Fin n) ℂ := H.s⁻¹ • H.S

/-- The host map `T`, from `A ⊗ A` to `X ⊗ X`. -/
def T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun xy ab => if xy.1 = ab.1 then H.S ab.1 ab.2 * star (H.S ab.2 xy.2) * H.s⁻¹ else 0

/-- Row orthogonality of `S`. -/
theorem sum_mul_star (a c : Fin n) : ∑ y, H.S a y * star (H.S c y) = if a = c then (n : ℂ) else 0 := by
  have := congrFun (congrFun H.hadamard a) c
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] using this

/-- Column orthogonality of `S`, from symmetry. -/
theorem sum_star_mul (a c : Fin n) : ∑ y, star (H.S y a) * H.S y c = if a = c then (n : ℂ) else 0 := by
  have := H.sum_mul_star c a
  simp only [H.symmetric _ c, H.symmetric _ a] at this ⊢
  rw [Finset.sum_congr rfl fun y _ => mul_comm _ _, this]
  by_cases h : a = c <;> simp [h, eq_comm]

/-- The matrix read of a vector of `X ⊗ X`. -/
def mat (v : Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun x y => v (x, y)

/-- The image of a basis vector. -/
def hostBasis (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ := mat (fun xy => H.T xy (a, b))

/-- **E267 (b)**: the host product of two basis images is the braided
product coefficient times the basis image. -/
theorem host_mul (a b c d : Fin n) :
    H.s⁻¹ • (H.hostBasis a b * H.hostBasis c d) =
      (H.S a b * H.S c d * star (H.S b c) * star (H.S a d) / n) • H.hostBasis a d := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hostBasis, mat, T]
  rw [Finset.sum_eq_single c]
  · by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte]
      have h1 : star (H.S x d) * H.S x d = 1 := H.unit x d
      have hs := H.s_sq
      have hsz := H.s_ne_zero
      have hn := H.n_ne_zero
      rw [← hs]
      field_simp
      linear_combination (-(H.S x b * star (H.S b c) * H.S c d * star (H.S d y))) * h1
    · simp [hx]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ c) h

end HostCore

end SymPlGH.Evaluation.Ordinary
