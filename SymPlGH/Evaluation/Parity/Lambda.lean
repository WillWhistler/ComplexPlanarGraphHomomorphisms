module

public import SymPlGH.Evaluation.Parity.OrderTest
public import SymPlGH.Problem.Projecting.ProjectingHalfAlgebraicRegular
public import SymPlGH.Problem.Projecting.ProjectingHalfTriangleSlice

/-!
# The phased columns `Λ` and the sorted edge

See Section 16. For a commuting
family of mixed triangle matrices the joint eigenbasis
(`ProjectingHalf.exists_algebraic_regular_block`) gives the regular
block `Λ = √n G` with `G` unitary, column sums `1` and the triangle law
(the multiplication and unit identities of the regular block). Each `Λ(c,r)` is the
conjugate of an eigenvalue of `U_c`, and `U_c` is conjugate by a
diagonal unitary to `S̄ / √n`. So `S^p = μ I` makes `Λ(c,r)^p` constant,
and all entries of `Λ` have torsion ratios (the order test).

The sorted edge `B(x, α) = β_x² Λ(i(x), α)` is then a periodic lift with
singleton right classes, sorted core `Λ / κ` and scalar `κ = Λ(c₀, r₀)`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.ProjectingSpider SymPlGH.Assembly
open scoped BigOperators Matrix

variable {n : ℕ}

/-- The mixed triangle matrix as a diagonal conjugate of `S̄ / √n`. -/
theorem triangleSlice_eq_diag (H : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (c : Fin n) :
    triangleSlice H s c =
      s⁻¹ • (Matrix.diagonal (fun j => star (H c j)) * H.map star *
        Matrix.diagonal (fun j => H c j)) := by
  ext i j
  simp only [triangleSlice, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.map_apply, smul_eq_mul]
  ring

/-- The diagonal of a unimodular row times the diagonal of its conjugates is the identity. -/
theorem diag_unit_mul (H : Matrix (Fin n) (Fin n) ℂ) (hunit : ∀ a b, H a b * star (H a b) = 1)
    (c : Fin n) :
    Matrix.diagonal (fun j => H c j) * Matrix.diagonal (fun j => star (H c j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  exact hunit c j

/-- The diagonal of the conjugates of a unimodular row times the diagonal of the row is the
    identity. -/
theorem diag_unit_mul_rev (H : Matrix (Fin n) (Fin n) ℂ) (hunit : ∀ a b, H a b * star (H a b) = 1)
    (c : Fin n) :
    Matrix.diagonal (fun j => star (H c j)) * Matrix.diagonal (fun j => H c j) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  rw [mul_comm]
  exact hunit c j

/-- Powers of a unitary conjugate are unitary conjugates of the powers. -/
theorem conj_pow (G D : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ * G = 1) (p : ℕ) :
    (G * D * Gᴴ) ^ p = G * D ^ p * Gᴴ := by
  induction p with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact (mul_eq_one_comm.mp hG).symm
  | succ p ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᴴ G, hG, Matrix.one_mul]

/-- Powers of a mixed triangle matrix. -/
theorem triangleSlice_pow (H : Matrix (Fin n) (Fin n) ℂ) (s : ℂ)
    (hunit : ∀ a b, H a b * star (H a b) = 1) (c : Fin n) (p : ℕ) :
    triangleSlice H s c ^ p =
      (s⁻¹) ^ p • (Matrix.diagonal (fun j => star (H c j)) * (H.map star) ^ p *
        Matrix.diagonal (fun j => H c j)) := by
  induction p with
  | zero =>
    simp only [pow_zero, one_smul, Matrix.mul_one]
    exact (diag_unit_mul_rev H hunit c).symm
  | succ p ih =>
    rw [pow_succ, ih, triangleSlice_eq_diag, smul_mul_smul_comm, ← pow_succ]
    congr 1
    have hd := diag_unit_mul H hunit c
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), hd, Matrix.one_mul,
      ← Matrix.mul_assoc, pow_succ]

/-- **Eigenvalues of the slices are constant to the power `p`** when
`S^p` is scalar. -/
theorem regular_pow_const (P : ProjectingHalf n) (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : Gᴴ * G = 1) (tri : TriangleLaw P.H G) {p : ℕ} {μ : ℂ}
    (hS : P.H ^ p = μ • (1 : Matrix (Fin n) (Fin n) ℂ)) (c r : Fin n) :
    star (P.scale * G c r) ^ p = (P.scale⁻¹) ^ p * star μ := by
  have hbar : (P.H.map star) ^ p = star μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have : (P.H.map star) ^ p = (P.H ^ p).map star := by
      rw [show P.H.map star = (starRingEnd ℂ).mapMatrix P.H from rfl, ← map_pow]
      rfl
    rw [this, hS]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  have hpow := congrArg (· ^ p) (P.slice_eq_of_triangleLaw G tri c)
  have hslice : P.slice c ^ p = ((P.scale⁻¹) ^ p * star μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold ProjectingHalf.slice
    rw [triangleSlice_pow P.H P.scale P.entry_unit c p, hbar, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, diag_unit_mul_rev P.H P.entry_unit c, smul_smul]
  rw [conj_pow G _ hG] at hpow
  have hD : (Matrix.diagonal fun r => star (P.scale * G c r)) ^ p =
      ((P.scale⁻¹) ^ p * star μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have e := congrArg (fun X => Gᴴ * X * G) (hpow.symm.trans hslice)
    beta_reduce at e
    rw [show Gᴴ * (G * (Matrix.diagonal fun r => star (P.scale * G c r)) ^ p * Gᴴ) * G =
        (Gᴴ * G) * (Matrix.diagonal fun r => star (P.scale * G c r)) ^ p * (Gᴴ * G) by
      simp only [Matrix.mul_assoc], hG, Matrix.one_mul, Matrix.mul_one] at e
    rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hG]
  have := congrFun (congrFun hD r) r
  rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq] at this
  simpa using this

section Sorted

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)
  (F : Matrix (Fin L.order) (Fin L.order) ℂ) (c0 r0 : Fin L.order)
  (hunit : ∀ c r, F c r * star (F c r) = 1)
  (hhad : F * Fᴴ = (L.order : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ))
  (htor : ∀ c r, ∃ k, 0 < k ∧ (F c r / F c0 r0) ^ k = 1)

include hunit in
/-- The entries of the phased columns are nonzero. -/
theorem regular_ne_zero (c r : Fin L.order) : F c r ≠ 0 := by
  intro h; have := hunit c r; rw [h, zero_mul] at this; exact zero_ne_one this

/-- **The sorted edge** `B(x, α) = β_x² Λ(i(x), α)` of Section 16 as a
periodic lift with singleton right classes, sorted core `Λ / κ` and
scalar `κ = Λ(c₀, r₀)`. -/
def sortedLiftOf : PeriodicLift (fun x α => L.rowPhase x ^ 2 * F (L.rowClass x) α) where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := id
  rowSize := L.rowSize
  colSize := 1
  rowSize_pos := L.rowSize_pos
  colSize_pos := Nat.one_pos
  row_card := L.row_card
  col_card a := by simp
  scale := F c0 r0
  scale_ne_zero := regular_ne_zero L F hunit c0 r0
  rowPhase x := L.rowPhase x ^ 2
  colPhase _ := 1
  core := Matrix.of fun a b => F a b / F c0 r0
  rowPhase_torsion x := by
    obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
    exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩
  colPhase_torsion _ := ⟨1, Nat.one_pos, one_pow 1⟩
  core_torsion a b := htor a b
  hadamard := by
    have hk : F c0 r0 * star (F c0 r0) = 1 := hunit c0 r0
    have hk0 := regular_ne_zero L F hunit c0 r0
    have hks : star (F c0 r0) ≠ 0 := by
      intro h; rw [h, mul_zero] at hk; exact zero_ne_one hk
    ext a a'
    have h := congrFun (congrFun hhad a) a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_div₀] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    linear_combination (-(F a j * star (F a' j))) * hk
  entry x α := by
    simp only [Matrix.of_apply, id, mul_one]
    field_simp [regular_ne_zero L F hunit c0 r0]

end Sorted

end SymPlGH.Evaluation.Parity
