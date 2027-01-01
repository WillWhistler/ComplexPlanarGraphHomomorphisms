module

public import SymPlGH.Evaluation.Odd.Fine.PinDiagCut

/-!
# Pin-separated matrices (Section 15)

See Section 15.

`BlockSep sep M`: a pin-diagonal matrix (`RowCut`, `ColCut` at every pin) whose blocks at pins related by `sep` are
orthogonal, `M_xᴴ M_y = 0`.

* `BlockSep.conj_oneKron`: the property passes to `(1 ⊗ n) M (1 ⊗ n')` for `nᴴ n = 1`;
* `blockSep_rtensor_ltensor_diag`: **the right tensor rule of the left tensor rule of `diag z ⊗ 1` through the cable
  of two magic passages** is separated across different first points, for a weight supported on one first point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A pin-diagonal matrix whose blocks at related pins are orthogonal.** -/
def BlockSep {A : Type} [Fintype A] [DecidableEq A] (sep : X → X → Prop) (M : Matrix (X × A) (X × A) ℂ) : Prop :=
  (∀ x, RowCut x M ∧ ColCut x M) ∧ ∀ x y, sep x y → (pointBlock x M)ᴴ * pointBlock y M = 0

/-- **Separation passes to the conjugate by pin-trivial isometries.** -/
theorem BlockSep.conj_oneKron {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {sep : X → X → Prop} {M : Matrix (X × B) (X × B) ℂ} (hM : BlockSep sep M)
    {N : Matrix (X × A) (X × B) ℂ} {N' : Matrix (X × B) (X × A) ℂ} (n : Matrix A B ℂ) (n' : Matrix B A ℂ)
    (hN : N = (1 : Matrix X X ℂ) ⊗ₖ n) (hN' : N' = (1 : Matrix X X ℂ) ⊗ₖ n') (hn : nᴴ * n = 1) :
    BlockSep sep (N * M * N') := by
  subst hN hN'
  have hblk : ∀ x, pointBlock x (((1 : Matrix X X ℂ) ⊗ₖ n) * M * ((1 : Matrix X X ℂ) ⊗ₖ n')) =
      n * pointBlock x M * n' := by
    intro x
    rw [pointBlock_mul_of_rowCut ((rowCut_one_kron n).mul (hM.1 x).1), pointBlock_mul_of_rowCut (rowCut_one_kron n)]
    congr 1
    · congr 1
      ext a b; simp [pointBlock, Matrix.kroneckerMap_apply]
    · ext a b; simp [pointBlock, Matrix.kroneckerMap_apply]
  refine ⟨fun x => ⟨((rowCut_one_kron n).mul (hM.1 x).1).mul (rowCut_one_kron n'),
    ((colCut_one_kron n).mul (hM.1 x).2).mul (colCut_one_kron n')⟩, fun x y h => ?_⟩
  rw [hblk, hblk]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc nᴴ n, hn, Matrix.one_mul, ← Matrix.mul_assoc (pointBlock x M)ᴴ, hM.2 x y h,
    Matrix.zero_mul, Matrix.mul_zero]

/-- **The right tensor rule of the left tensor rule of a diagonal through a cable of two magic passages is separated
across different first points**, for a weight whose support has one first point. -/
theorem blockSep_rtensor_ltensor_diag {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {Z Y W : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1)) (hc : CheckerboardBlockProjections (Opened.cablePass P))
    (z : (∀ i, C i) → ℂ) (hz : ∀ A B, z A ≠ 0 → z B ≠ 0 → A 0 = B 0) :
    BlockSep (fun x y : ∀ i, C i => x 0 ≠ y 0)
      (rtensorMat (ltensorMat (Opened.cablePass P) (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ))) W) := by
  have hg : ∀ (a a' : ∀ i, C i) (u w : Y), a ≠ a' → (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ)) (a, u) (a', w) = 0 :=
    fun a a' u w h => by simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ h]
  have hpd := ltensorMat_pinDiag_of_magic hc hg
  refine ⟨fun x => ⟨fun a x' b hx => ?_, fun x' a b hx => ?_⟩, fun x y h => ?_⟩
  · obtain ⟨⟨u, v⟩, w⟩ := a
    obtain ⟨⟨u', v'⟩, w'⟩ := b
    simp only [rtensorMat, Matrix.of_apply]
    rw [hpd x x' _ _ (Ne.symm hx), zero_mul]
  · obtain ⟨⟨u, v⟩, w⟩ := a
    obtain ⟨⟨u', v'⟩, w'⟩ := b
    simp only [rtensorMat, Matrix.of_apply]
    rw [hpd x' x _ _ hx, zero_mul]
  · rw [pointBlock_rtensorMat, pointBlock_rtensorMat, pointBlock_ltensorMat_diag hc, pointBlock_ltensorMat_diag hc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      cablePass_two_weighted_orth P h0 h1 z hz h, Matrix.zero_kronecker, Matrix.zero_kronecker]

/-- **Products of blocks of a cable of two commuting magic passages across different second points vanish** for
weights supported on one point of the second factor. -/
theorem cablePass_two_term_snd {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1))
    (hcomm : ∀ a c a' c', passageBlock (P 0) a c * passageBlock (P 1) a' c' =
      passageBlock (P 1) a' c' * passageBlock (P 0) a c)
    {A B x y : ∀ i, C i} (hAB : A 1 = B 1) (hxy : x 1 ≠ y 1) :
    (passageBlock (Opened.cablePass P) A x)ᴴ * passageBlock (Opened.cablePass P) B y = 0 := by
  rw [cablePass_two_block, cablePass_two_block, Matrix.conjTranspose_mul, (h0.hermitian (A 0) (x 0)).eq,
    (h1.hermitian (A 1) (x 1)).eq, ← hcomm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (passageBlock (P 1) (A 1) (x 1)), ← hcomm, Matrix.mul_assoc,
    hAB, h1.rowProduct (B 1) (x 1) (y 1), ite_eq_right hxy]
  simp only [Matrix.mul_zero]

/-- **Weighted sums of blocks of a cable of two commuting magic passages are orthogonal across different second
points**, for a weight whose support has one second point. -/
theorem cablePass_two_weighted_orth_snd {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1))
    (hcomm : ∀ a c a' c', passageBlock (P 0) a c * passageBlock (P 1) a' c' =
      passageBlock (P 1) a' c' * passageBlock (P 0) a c) (z : (∀ i, C i) → ℂ)
    (hz : ∀ A B, z A ≠ 0 → z B ≠ 0 → A 1 = B 1) {x y : ∀ i, C i} (hxy : x 1 ≠ y 1) :
    (∑ A, z A • passageBlock (Opened.cablePass P) A x)ᴴ * (∑ B, z B • passageBlock (Opened.cablePass P) B y) = 0 := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  by_cases hA : z A = 0
  · simp [hA]
  by_cases hB : z B = 0
  · simp [hB]
  simp [cablePass_two_term_snd P h0 h1 hcomm (hz A B hA hB) hxy]

/-- **The right tensor rule of the left tensor rule of a diagonal through a cable of two commuting magic passages is
separated across different second points**, for a weight whose support has one second point. -/
theorem blockSep_rtensor_ltensor_diag_snd {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {Z Y W : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : ∀ i, Matrix (Z × C i) (C i × Z) ℂ) (h0 : CheckerboardBlockProjections (P 0))
    (h1 : CheckerboardBlockProjections (P 1)) (hc : CheckerboardBlockProjections (Opened.cablePass P))
    (hcomm : ∀ a c a' c', passageBlock (P 0) a c * passageBlock (P 1) a' c' =
      passageBlock (P 1) a' c' * passageBlock (P 0) a c)
    (z : (∀ i, C i) → ℂ) (hz : ∀ A B, z A ≠ 0 → z B ≠ 0 → A 1 = B 1) :
    BlockSep (fun x y : ∀ i, C i => x 1 ≠ y 1)
      (rtensorMat (ltensorMat (Opened.cablePass P) (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ))) W) := by
  have hg : ∀ (a a' : ∀ i, C i) (u w : Y), a ≠ a' → (Matrix.diagonal z ⊗ₖ (1 : Matrix Y Y ℂ)) (a, u) (a', w) = 0 :=
    fun a a' u w h => by simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ h]
  have hpd := ltensorMat_pinDiag_of_magic hc hg
  refine ⟨fun x => ⟨fun a x' b hx => ?_, fun x' a b hx => ?_⟩, fun x y h => ?_⟩
  · obtain ⟨⟨u, v⟩, w⟩ := a
    obtain ⟨⟨u', v'⟩, w'⟩ := b
    simp only [rtensorMat, Matrix.of_apply]
    rw [hpd x x' _ _ (Ne.symm hx), zero_mul]
  · obtain ⟨⟨u, v⟩, w⟩ := a
    obtain ⟨⟨u', v'⟩, w'⟩ := b
    simp only [rtensorMat, Matrix.of_apply]
    rw [hpd x' x _ _ hx, zero_mul]
  · rw [pointBlock_rtensorMat, pointBlock_rtensorMat, pointBlock_ltensorMat_diag hc, pointBlock_ltensorMat_diag hc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      cablePass_two_weighted_orth_snd P h0 h1 hcomm z hz h, Matrix.zero_kronecker, Matrix.zero_kronecker]

/-- **A self-adjoint matrix fixed on the left by a separated matrix is separated**: its blocks at related pins are
orthogonal. -/
theorem blockSep_of_fix {A : Type} [Fintype A] [DecidableEq A] {sep : X → X → Prop}
    {K C : Matrix (X × A) (X × A) ℂ} (hKC : K = C * K) (hK : Kᴴ = K) (hC : BlockSep sep C) {x y : X}
    (h : sep x y) : pointBlock x K * pointBlock y K = 0 := by
  have hb : ∀ τ, pointBlock τ K = pointBlock τ C * pointBlock τ K :=
    fun τ => (congrArg (pointBlock τ) hKC).trans (pointBlock_mul_of_rowCut (hC.1 τ).1 K)
  have hh : ∀ τ, (pointBlock τ K)ᴴ = pointBlock τ K := fun τ => by rw [← pointBlock_conjTranspose, hK]
  have kx : pointBlock x K = pointBlock x K * (pointBlock x C)ᴴ := by
    conv_lhs => rw [← hh x, hb x, Matrix.conjTranspose_mul, hh x]
  rw [kx, hb y, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pointBlock y C), hC.2 x y h, Matrix.zero_mul,
    Matrix.mul_zero]

end SymPlGH.Evaluation.Odd.Fine
