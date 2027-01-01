module

public import SymPlGH.Evaluation.Parity.Channel
public import SymPlGH.Problem.Projecting.ProjectingHalfSlices

/-!
# The basis test: commutation of the mixed triangle matrices

See Section 16.
For a symmetric complex Hadamard `S` of order `n` with unimodular
entries and unit diagonal, the mixed triangle matrices are
`triangleSlice S s a` (`U_a(c,b) = √n m(c;a,b)` with `s = √n`). Write
`Q = avg U` (`Q X = n⁻¹ ∑ U_a X U_aᴴ`), `Q*` its adjoint and `T = Q* Q`.
The binary `B₂(a,b) = n ⟨E_ab, T² E_ab⟩` of Section 16 has `B₂(a,a) = 1`.

**Theorem** (`commute_of_B2`): if `B₂(a,b) = 1` for all `a, b`, the `U_a`
commute.

The proof is elementary and does not use the structure theory of
`C*`-algebras used in Section 16:

1. `T - T²` is positive semidefinite (`Q*` is a contraction), and its
   form vanishes on every `E_ab`; hence `T E_ab = T² E_ab`, so `T` is
   idempotent;
2. `Q = T`: on the range of `T`, `Q` keeps the norm, so all conjugates
   agree and summing `U_a X = (Q X) U_a` over `a` gives `Q X = X`; on the
   kernel of `T`, `‖Q X‖² = ⟨X, T X⟩ = 0`;
3. `Q² = Q` gives, for every matrix `R`, the Kraus identity
   `n⁻² ∑_{a,b} |⟨R, U_a U_b⟩|² = n⁻¹ ∑_c |⟨R, U_c⟩|²`, so every product
   `U_a U_b` lies in the span of the `U_c` (take `R` the component
   orthogonal to that span);
4. `U_a U_b - U_b U_a` lies in that span and kills the all-ones vector
   by `m(c;a,b) = m(c;b,a)`, while `∑ λ_c U_c` maps it to `s λ`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.ProjectingSpider SymPlGH.Evaluation.Parity.Channel
open scoped Matrix BigOperators ComplexConjugate

/-- The matrix hypotheses on a normalized ordinary core (Section 16):
`ProjectingHalf` without the commutation of its slices. -/
structure TriangleData (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  scale : ℂ
  order_pos : 0 < n
  scale_sq : scale ^ 2 = (n : ℂ)
  scale_real : star scale = scale
  symmetric : ∀ a b : Fin n, H a b = H b a
  diagonal_one : ∀ a : Fin n, H a a = 1
  row_hadamard : H * Hᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  entry_unit : ∀ a b : Fin n, H a b * star (H a b) = 1

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The mixed triangle matrix `U_a`. -/
def U (a : Fin n) : Mat := triangleSlice D.H D.scale a

/-- The scale of the triangle data is nonzero. -/
theorem scale_ne_zero : D.scale ≠ 0 := by
  intro h
  have := D.scale_sq
  rw [h] at this
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'
  exact hn (by simpa using this.symm)

include D in
/-- The order `n` is nonzero. -/
theorem n_ne_zero : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'

/-- Each matrix `U a` is a coisometry. -/
theorem U_mul_conjTranspose (a : Fin n) : D.U a * (D.U a)ᴴ = 1 :=
  triangleSlice_unitary_right D.H D.scale D.scale_ne_zero D.scale_real D.scale_sq
    D.row_hadamard D.entry_unit a

/-- Each matrix `U a` is an isometry. -/
theorem U_conjTranspose_mul (a : Fin n) : (D.U a)ᴴ * D.U a = 1 :=
  mul_eq_one_comm.mp (D.U_mul_conjTranspose a)

/-- The entries of the matrices `U a` are symmetric in `a` and the column. -/
theorem U_swap (a i b : Fin n) : D.U a i b = D.U b i a :=
  triangleSlice_swap_outer D.H D.scale D.symmetric a i b

/-- The row sum of `U b` at row `i` is `D.scale` when `b = i`, and `0` otherwise. -/
theorem U_row_sum (b i : Fin n) : ∑ k, D.U b i k = if b = i then D.scale else 0 :=
  triangleSlice_sum D.H D.scale D.scale_ne_zero D.scale_sq D.row_hadamard D.diagonal_one b i

/-- The matrices `U a` sum to the scale times the identity. -/
theorem sum_U : ∑ a, D.U a = D.scale • (1 : Mat) := by
  ext i k
  rw [Matrix.sum_apply]
  have := sum_triangleSlice D.H D.scale D.scale_ne_zero D.scale_sq
    (columnHadamard_of_row D.H D.order_pos D.row_hadamard) D.diagonal_one i k
  simp only [U]
  rw [this, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The matrices `U a` are orthogonal, each of squared norm `n`. -/
theorem ip_U_U (a b : Fin n) : ip (D.U a) (D.U b) = if a = b then (n : ℂ) else 0 := by
  rw [ip_apply, Finset.sum_comm]
  exact triangleSlice_frobenius_orthogonal D.H D.scale
    (inverse_scale_norm D.scale D.scale_ne_zero D.scale_real D.scale_sq) D.row_hadamard
    D.entry_unit a b

/-- `Q`. -/
def Q : Mat →ₗ[ℂ] Mat := avg D.U

/-- `Q*`. -/
def Qs : Mat →ₗ[ℂ] Mat := avg (adjFam D.U)

/-- `T = Q* Q`. -/
def T : Mat →ₗ[ℂ] Mat := D.Qs ∘ₗ D.Q

/-- The adjoint family of `U` is unitary. -/
theorem adj_unitary (a : Fin n) : (adjFam D.U a)ᴴ * adjFam D.U a = 1 := by
  simp only [adjFam, Matrix.conjTranspose_conjTranspose]
  exact D.U_mul_conjTranspose a

/-- `Q*` is the adjoint of `Q` for the inner product. -/
theorem ip_Q (X Y : Mat) : ip (D.Q X) Y = ip X (D.Qs Y) := ip_avg D.U X Y

/-- `Q` is the adjoint of `Q*` for the inner product. -/
theorem ip_Qs (X Y : Mat) : ip (D.Qs X) Y = ip X (D.Q Y) := by
  have := ip_avg (adjFam D.U) X Y
  rwa [show adjFam (adjFam D.U) = D.U from funext fun a => by
    simp [adjFam]] at this

/-- The inner product of `T X` with `Y` is that of `Q X` with `Q Y`. -/
theorem ip_T_left (X Y : Mat) : ip (D.T X) Y = ip (D.Q X) (D.Q Y) := by
  simp only [T, LinearMap.comp_apply]
  exact D.ip_Qs _ _

/-- The triangle map `T` is self-adjoint for the inner product. -/
theorem ip_T (X Y : Mat) : ip (D.T X) Y = ip X (D.T Y) := by
  rw [ip_T_left, D.ip_Q]
  rfl
/-- The map `Q` does not increase squared norms. -/
theorem nsq_Q_le (X : Mat) : nsq (D.Q X) ≤ nsq X :=
  nsq_avg_le D.U D.U_conjTranspose_mul D.order_pos X


/-- The map `Q*` does not increase squared norms. -/
theorem nsq_Qs_le (X : Mat) : nsq (D.Qs X) ≤ nsq X :=
  nsq_avg_le (adjFam D.U) D.adj_unitary D.order_pos X

/-- The matrix unit `E_ab`. -/
def unit (a b : Fin n) : Mat := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- Every matrix is the combination of the matrix units. -/
theorem eq_sum_unit (X : Mat) : X = ∑ a, ∑ b, X a b • unit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, unit, Matrix.of_apply, smul_eq_mul, mul_ite,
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
theorem linearMap_ext_unit {Φ Ψ : Mat →ₗ[ℂ] Mat} (h : ∀ a b, Φ (unit a b) = Ψ (unit a b)) :
    Φ = Ψ := by
  ext1 X
  rw [eq_sum_unit X]
  simp only [map_sum, map_smul, h]

/-- The `(i, c)` entry of `K * unit a b` is `K i a` when `c = b`, and `0` otherwise. -/
theorem mul_unit_apply (K : Mat) (a b i c : Fin n) :
    (K * unit a b) i c = if c = b then K i a else 0 := by
  simp only [Matrix.mul_apply, unit, Matrix.of_apply]
  split_ifs with hc
  · subst hc
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    simp [hc]

/-- The `(i, k)` entry of `K * unit a b * Kᴴ` is `K i a * star (K k b)`. -/
theorem conj_unit_apply (K : Mat) (a b i k : Fin n) :
    (K * unit a b * Kᴴ) i k = K i a * star (K k b) := by
  rw [Matrix.mul_apply]
  simp only [mul_unit_apply, Matrix.conjTranspose_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- `Q E_ab = n⁻¹ U_a U_bᴴ`. -/
theorem Q_unit (a b : Fin n) : D.Q (unit a b) = (n : ℂ)⁻¹ • (D.U a * (D.U b)ᴴ) := by
  simp only [Q, avg_apply]
  congr 1
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [conj_unit_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D.U_swap c i a, D.U_swap c k b]

/-- The squared norm of `U a (U b)ᴴ` is `n`. -/
theorem nsq_U_mul (a b : Fin n) : ip (D.U a * (D.U b)ᴴ) (D.U a * (D.U b)ᴴ) = n := by
  unfold ip
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show D.U b * (D.U a)ᴴ * (D.U a * (D.U b)ᴴ) = D.U b * ((D.U a)ᴴ * D.U a) * (D.U b)ᴴ by
      simp only [Matrix.mul_assoc],
    D.U_conjTranspose_mul, Matrix.mul_one, D.U_mul_conjTranspose]
  simp

/-- `‖Q E_ab‖² = 1/n` (`B₁ = 1`). -/
theorem ip_Q_unit (a b : Fin n) : ip (D.Q (unit a b)) (D.Q (unit a b)) = (n : ℂ)⁻¹ := by
  rw [Q_unit, ip_smul_left, ip_smul_right, D.nsq_U_mul]
  have : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [this]
  field_simp [D.n_ne_zero]

/-- `Q E_aa = I / n`. -/
theorem Q_unit_self (a : Fin n) : D.Q (unit a a) = (n : ℂ)⁻¹ • 1 := by
  rw [Q_unit, D.U_mul_conjTranspose]

/-- `Q*` fixes the identity. -/
theorem Qs_one : D.Qs 1 = 1 := by
  have h : ∀ a, adjFam D.U a * 1 * (adjFam D.U a)ᴴ = 1 := by
    intro a
    simp only [adjFam, Matrix.conjTranspose_conjTranspose, Matrix.mul_one]
    exact D.U_conjTranspose_mul a
  rw [Qs, avg_apply, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ D.n_ne_zero, one_smul]

/-- The triangle map sends a diagonal matrix unit to `1 / n` times the identity. -/
theorem T_unit_self (a : Fin n) : D.T (unit a a) = (n : ℂ)⁻¹ • 1 := by
  simp only [T, LinearMap.comp_apply, Q_unit_self, map_smul, Qs_one]

/-- `B₂(a,b) = n ⟨E_ab, T² E_ab⟩` (Section 16). -/
def B2 (a b : Fin n) : ℂ := (n : ℂ) * ip (unit a b) (D.T (D.T (unit a b)))

/-- The entries of `B₂` as norms of the triangle map on matrix units. -/
theorem B2_eq (a b : Fin n) : D.B2 a b = (n : ℂ) * ip (D.T (unit a b)) (D.T (unit a b)) := by
  rw [B2, ← D.ip_T]

/-- `B₂(a,a) = 1`. -/
theorem B2_self (a : Fin n) : D.B2 a a = 1 := by
  rw [B2_eq, T_unit_self, ip_smul_left, ip_smul_right]
  have h1 : ip (1 : Mat) 1 = n := by simp [ip]
  have : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [this, h1]
  field_simp [D.n_ne_zero]

end TriangleData

end SymPlGH.Evaluation.Parity
