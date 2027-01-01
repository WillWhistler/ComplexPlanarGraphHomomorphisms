module

public import SymPlGH.Hardness.Ordinary.Channel.WordBridge

/-!
# Commuting slices give `B₂ ≡ 1`

The converse of the averaging criterion `TriangleData.commute_of_B2`: for a
symmetric complex Hadamard matrix with unimodular entries and unit diagonal,
if the triangle slices `U_a` commute, then every entry of the matrix
`B₂(a, b) = n ⟨E_ab, T² E_ab⟩` equals one.

Proof. The slices are unitary, so commuting slices also commute with the
adjoints of the others. Hence every conjugation `X ↦ U_cᴴ X U_c` fixes the
products `U_a U_bᴴ`, and the adjoint average `Q*` fixes
`Q E_ab = n⁻¹ U_a U_bᴴ`. So `T E_ab = Q* Q E_ab = Q E_ab`, whose squared norm
is `1/n`, and `B₂(a, b) = n ‖T E_ab‖² = 1`. No simultaneous diagonalisation
is needed.

The same holds for the Gram form `bTwo` of any symmetric complex Hadamard
matrix with unit diagonal on a finite index set, whose slices are
`Channel.slice` (`bTwo_eq_one_of_slices_commute`), and with
`commute_of_B2` the two conditions are equivalent
(`TriangleData.B2_eq_one_iff_commute`, `bTwo_eq_one_iff_slices_commute`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SliceAverage

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Parity.Channel
open SymPlGH.Hardness.Ordinary.Channel
open scoped Matrix BigOperators

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

/-- A slice commuting with another commutes with its adjoint. -/
theorem conjTranspose_commute {a c : Fin n} (h : Commute (D.U a) (D.U c)) :
    Commute (D.U a)ᴴ (D.U c) := by
  have hu := D.U_conjTranspose_mul a
  have hv := D.U_mul_conjTranspose a
  -- `U_aᴴ U_c = U_aᴴ U_c U_a U_aᴴ = U_aᴴ U_a U_c U_aᴴ = U_c U_aᴴ`
  change (D.U a)ᴴ * D.U c = D.U c * (D.U a)ᴴ
  calc (D.U a)ᴴ * D.U c = (D.U a)ᴴ * D.U c * (D.U a * (D.U a)ᴴ) := by rw [hv, Matrix.mul_one]
    _ = (D.U a)ᴴ * (D.U c * D.U a) * (D.U a)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (D.U a)ᴴ * (D.U a * D.U c) * (D.U a)ᴴ := by rw [h.eq]
    _ = ((D.U a)ᴴ * D.U a) * D.U c * (D.U a)ᴴ := by simp only [Matrix.mul_assoc]
    _ = D.U c * (D.U a)ᴴ := by rw [hu, Matrix.one_mul]

/-- Under commuting slices, conjugation by any slice fixes `U_a U_bᴴ`. -/
theorem conj_fix (h : ∀ a b, Commute (D.U a) (D.U b)) (a b c : Fin n) :
    (D.U c)ᴴ * (D.U a * (D.U b)ᴴ) * D.U c = D.U a * (D.U b)ᴴ := by
  have hca : Commute (D.U c)ᴴ (D.U a) := conjTranspose_commute D (h c a)
  have hbc : Commute (D.U b)ᴴ (D.U c) := conjTranspose_commute D (h b c)
  calc (D.U c)ᴴ * (D.U a * (D.U b)ᴴ) * D.U c
      = ((D.U c)ᴴ * D.U a) * ((D.U b)ᴴ * D.U c) := by simp only [Matrix.mul_assoc]
    _ = (D.U a * (D.U c)ᴴ) * (D.U c * (D.U b)ᴴ) := by rw [hca.eq, hbc.eq]
    _ = D.U a * ((D.U c)ᴴ * D.U c) * (D.U b)ᴴ := by simp only [Matrix.mul_assoc]
    _ = D.U a * (D.U b)ᴴ := by rw [D.U_conjTranspose_mul, Matrix.mul_one]

/-- The adjoint average fixes every matrix fixed by all its conjugations. -/
theorem Qs_eq_self_of_fix {X : Matrix (Fin n) (Fin n) ℂ} (hX : ∀ c, (D.U c)ᴴ * X * D.U c = X) :
    D.Qs X = X := by
  have hterm : ∀ c, adjFam D.U c * X * (adjFam D.U c)ᴴ = X := by
    intro c
    simp only [adjFam, Matrix.conjTranspose_conjTranspose]
    exact hX c
  rw [TriangleData.Qs, avg_apply, Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ D.n_ne_zero, one_smul]

/-- Under commuting slices, `T E_ab = Q E_ab`. -/
theorem T_unit_of_commute (h : ∀ a b, Commute (D.U a) (D.U b)) (a b : Fin n) :
    D.T (TriangleData.unit a b) = D.Q (TriangleData.unit a b) := by
  change D.Qs (D.Q (TriangleData.unit a b)) = D.Q (TriangleData.unit a b)
  refine Qs_eq_self_of_fix D fun c => ?_
  rw [TriangleData.Q_unit, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (conj_fix D h a b c)

/-- **The converse of the averaging criterion**: if the triangle slices
commute, every entry of `B₂` is one. -/
theorem B2_eq_one_of_commute (h : ∀ a b, Commute (D.U a) (D.U b)) (a b : Fin n) :
    D.B2 a b = 1 := by
  rw [TriangleData.B2_eq, T_unit_of_commute D h, TriangleData.ip_Q_unit]
  exact mul_inv_cancel₀ D.n_ne_zero

/-- **The averaging criterion and its converse**: `B₂ ≡ 1` exactly when the
triangle slices commute. -/
theorem B2_eq_one_iff_commute :
    (∀ a b, D.B2 a b = 1) ↔ ∀ a b, Commute (D.U a) (D.U b) :=
  ⟨fun h => D.commute_of_B2 h, fun h => B2_eq_one_of_commute D h⟩

end TriangleData

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- Commutation of the slices of `H` transported to the triangle data read
through an enumeration. -/
theorem triangleDataOf_commute_iff (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    (hdiag : ∀ i, H i i = 1) {n : ℕ} (e : Fin n ≃ ι) (hn : 0 < n) (c d : Fin n) :
    Commute ((triangleDataOf hH hsym hdiag e hn).U c) ((triangleDataOf hH hsym hdiag e hn).U d) ↔
      Commute (slice H (e c)) (slice H (e d)) := by
  set D := triangleDataOf hH hsym hdiag e hn
  have hs : D.scale ≠ 0 := D.scale_ne_zero
  have hU : ∀ x, D.U x = D.scale⁻¹ • (slice H (e x)).submatrix e e := by
    intro x
    have h1 := TriangleBridge.slice_eq_smul D x
    change slice (H.submatrix e e) x = _ at h1
    rw [slice_submatrix] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hsub : ∀ A B : Matrix ι ι ℂ,
      Commute (A.submatrix e e) (B.submatrix e e) ↔ Commute A B := by
    intro A B
    change A.submatrix e e * B.submatrix e e = B.submatrix e e * A.submatrix e e ↔ A * B = B * A
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    constructor
    · intro h
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.submatrix e.symm e.symm) h
      simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
        using this
    · intro h; rw [h]
  rw [hU c, hU d, Commute.smul_left_iff₀ (inv_ne_zero hs), Commute.smul_right_iff₀ (inv_ne_zero hs),
    hsub]

variable (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
include hH hsym hdiag

/-- **Commuting slices give `B₂ ≡ 1`**, for a symmetric complex Hadamard
matrix with unit diagonal on any finite index set. -/
theorem bTwo_eq_one_of_slices_commute (h : ∀ c d, Commute (slice H c) (slice H d)) (a b : ι) :
    bTwo H a b = 1 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  set e := (Fintype.equivFin ι).symm
  rw [bTwo_eq_triangle hH hsym hdiag e hn, TriangleBridge.bTwo_eq_B2]
  exact TriangleData.B2_eq_one_of_commute _
    (fun c d => (triangleDataOf_commute_iff hH hsym hdiag e hn c d).mpr (h _ _)) _ _

/-- **`B₂ ≡ 1` exactly when the slices commute**, for a symmetric complex
Hadamard matrix with unit diagonal on any finite index set. -/
theorem bTwo_eq_one_iff_slices_commute :
    (∀ a b, bTwo H a b = 1) ↔ ∀ c d, Commute (slice H c) (slice H d) := by
  refine ⟨fun h c d => ?_, fun h => bTwo_eq_one_of_slices_commute hH hsym hdiag h⟩
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨c⟩
  set e := (Fintype.equivFin ι).symm
  have hc := (triangleDataOf_commute_iff hH hsym hdiag e hn (e.symm c) (e.symm d)).mp
    (TriangleBridge.commute_of_bTwo _ (fun x y => by
      have hxy := h (e x) (e y)
      rwa [bTwo_eq_triangle hH hsym hdiag e hn, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at hxy) _ _)
  simpa only [Equiv.apply_symm_apply] using hc

end General

end SymPlGH.Paper.SliceAverage
