module

public import SymPlGH.Paper.Section15PiecesT3_1572GapAlg

/-!
# Lemma 15.76 ((T3) insertion): a map from `𝒩` passed by the coordinates of a word

Let `C` be the passage of `𝒩` through a string `Y`, `PW w w″` the blocks of the passage of a word through `Y`, `X w″`
operators on `𝒩 ⊗ T`, and `a` a map from `𝒩` into `𝒩 ⊗ Y`. If the operators `X` exchange with the left
multiplications through the passage `Q` of `𝒩` through the word (`X_w (L_s ⊗ 1) = ∑ Q_{(i,j),(w,s)} (L_i ⊗ 1) X_j`),
and the word passes `a` unchanged in coordinates (`PW` and `Q` carry the coefficients `Fs` of `C a` to themselves),
then the operators `X` placed after `Y`, the coordinate `w` passing `Y`, follow `a ⊗ 1` as `X_w` precedes it
(`afterWord_arc`).

Paper: Lemma 15.76, (15.arcpass) and the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

section Arc

variable {k : ℕ} (A : RegAlgebra (Fin k) ℂ) {Y T W : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
  [Fintype W] [DecidableEq W]

/-- The map `a ⊗ 1` from `𝒩 ⊗ T` to `(𝒩 ⊗ Y) ⊗ T`, for a map `a` from `𝒩` into `𝒩 ⊗ Y`. -/
def arcKron (a : Matrix (Fin k × Y) (Fin k × Unit) ℂ) : Matrix ((Fin k × Y) × T) (Fin k × T) ℂ :=
  Matrix.of fun p r => a p.1 (r.1, ()) * if p.2 = r.2 then 1 else 0

theorem gap_sum4_perm {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have p1 : ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, f a b c d := fun a => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp only [p1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finset.sum_comm

include A in
/-- **Operators placed after a string follow a map from `𝒩` that the word passes** (Lemma 15.76). -/
theorem afterWord_arc (C : Matrix (Y × Fin k) (Fin k × Y) ℂ) (hC : Cᴴ * C = 1) (PW : W → W → Matrix Y Y ℂ)
    (X : W → Matrix (Fin k × T) (Fin k × T) ℂ) (Qc : Matrix (Fin k × W) (W × Fin k) ℂ)
    (hX : ∀ h s, X h * (leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix T T ℂ)) =
      ∑ i, ∑ j, Qc (i, j) (h, s) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix T T ℂ)) * X j))
    (a : Matrix (Fin k × Y) (Fin k × Unit) ℂ) (Fs : Y → Fin k → ℂ)
    (hF : ∀ y m n, (C * a) (y, m) (n, ()) = ∑ s, Fs y s * A.mul m (s, n))
    (harc : ∀ h j i y, ∑ h'', ∑ s, Qc (i, j) (h'', s) * ∑ y', PW h h'' y y' * Fs y' s =
      if h = j then Fs y i else 0)
    (h : W) :
    afterWord C PW h X * arcKron a = arcKron a * X h := by
  set Fcol : Fin k → Matrix Y Unit ℂ := fun s => Matrix.of fun y _ => Fs y s with hFcol
  set e2 : Fin k × T ≃ Unit × (Fin k × T) := (Equiv.punitProd (Fin k × T)).symm
  set e1 := Equiv.prodAssoc Y (Fin k) T
  set Lk : Fin k → Matrix (Fin k × T) (Fin k × T) ℂ := fun s => leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix T T ℂ)
  have hLk : ∀ s m t n t', Lk s (m, t) (n, t') = A.mul m (s, n) * if t = t' then 1 else 0 := by
    intro s m t n t'
    simp only [Lk, Matrix.kroneckerMap_apply, leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  -- `(C ⊗ 1)(a ⊗ 1)` in the coefficients `Fs`
  have hCa : (C ⊗ₖ (1 : Matrix T T ℂ)) * arcKron a = (∑ s, Fcol s ⊗ₖ Lk s).submatrix e1 e2 := by
    ext ⟨⟨y, m⟩, t⟩ ⟨n, t'⟩
    have e := hF y m n
    simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, arcKron, Matrix.of_apply,
      Matrix.one_apply, Matrix.submatrix_apply, Matrix.sum_apply, e1, e2, Equiv.prodAssoc_apply,
      Equiv.punitProd_symm_apply, hFcol, hLk]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    split_ifs with ht
    · first
        | exact e
        | (rw [Finset.sum_comm]; exact e)
        | (rw [Finset.sum_comm] at e; exact e)
    · simp
  -- the coordinates of `G (C ⊗ 1)(a ⊗ 1)`
  have hPF : ∀ i j, ∑ w', ∑ s, Qc (i, j) (w', s) • (PW h w' * Fcol s) = if h = j then Fcol i else 0 := by
    intro i j
    ext y u
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hFcol, Matrix.of_apply]
    rw [harc h j i y]
    split_ifs <;> simp
  have key : (∑ w', PW h w' ⊗ₖ X w') * (∑ s, Fcol s ⊗ₖ Lk s) = ∑ i, Fcol i ⊗ₖ (Lk i * X h) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
    simp only [Lk, hX, gap_kron_finsum, Matrix.kronecker_smul]
    calc _ = ∑ i, ∑ j, (∑ w', ∑ s, Qc (i, j) (w', s) • (PW h w' * Fcol s)) ⊗ₖ
            ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix T T ℂ)) * X j) := by
          simp only [gap_finsum_kron, Matrix.smul_kronecker]
          exact gap_sum4_perm _
      _ = _ := by
          simp only [hPF]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single h]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
  have hC1 : (Cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (C ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hC, Matrix.one_mul, Matrix.one_kronecker_one]
  have hXh : X h = ((1 : Matrix Unit Unit ℂ) ⊗ₖ X h).submatrix e2 e2 := by
    ext ⟨m, t⟩ ⟨n, t'⟩
    simp [e2, Matrix.kroneckerMap_apply]
  have hR : (∑ s, Fcol s ⊗ₖ Lk s).submatrix e1 e2 * X h = (∑ i, Fcol i ⊗ₖ (Lk i * X h)).submatrix e1 e2 := by
    conv_lhs => rw [hXh]
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold afterWord
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hCa, Matrix.submatrix_mul_equiv, key, ← hR, ← hCa,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC1, Matrix.one_mul]

end Arc

end SymPlGH.Paper.Section15Steps
