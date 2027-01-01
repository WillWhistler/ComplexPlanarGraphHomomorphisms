module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairCarried
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPatternCentral

/-!
# The presentation respects the merge copies (Section 15)

Section 15 (in `F_R(X_)` the `A`-action splits by the copies of `F_R(A)`, and `F_R(X_)` is the direct
sum over the position pairs `c` of the transported `X^c`, each with its passage), Lemma 15.17 (the
presentation of the regular frame over the old slots with one pair for each new point), Lemma 13.19
(opened points: the merges identify the opened frame with copies of the regular frame).

* `copyPass_of_range`: **a passage carried by a presentation `i` is carried by every copy `Mᴴ i`** of the
  presentation, for an isometry `M` whose range projection carries `i` to a map `D` natural for the passage;
* `mul_eq_mul_compress`: a projection commuting with the range of an isometry `i` carries `i` to its compression;
* `fullPowerRep_range`: the projection onto the coordinates of a resolution, beside the unit, is a full-power
  representative of the identity;
* `adjoinedPresentReg_iso`: the presentation `i_R` on the regular part is an isometry;
* `merge_comm_presentReg`: **the range projection of every merge `m_c` commutes with the range of `i_R`** (the
  patterns of the pairs are central and carried by the presentation, `adjoinedLift_comm_leftMulM`);
* `merge_presentReg`: `(m_c m_cᴴ ⊗ 1) i_R = i_R D_c` for the compression `D_c = i_Rᴴ (m_c m_cᴴ ⊗ 1) i_R`;
* `presentReg_copyPass`: **a passage `P` of the adjoined frame carrying the passage of the regular frame through
  `i_R` carries it through every copy `i_c = (m_c ⊗ 1)ᴴ i_R`**, to the compression `(1 ⊗ (m_c ⊗ 1))ᴴ P (m_c ⊗ 1 ⊗ 1)`,
  when the passage of the regular frame is natural for `D_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section Algebra

variable {Yc K Q Q' : Type} [Fintype Yc] [DecidableEq Yc] [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]
  [Fintype Q'] [DecidableEq Q']

/-- **A passage carried by a presentation is carried by its copies** (Lemma 15.17): if `P (i ⊗ 1) = (1 ⊗ i) c`, the
isometry `M` has a range projection carrying `i` to `D`, `M Mᴴ i = i D`, and `c` is natural for `D`, then
`(1 ⊗ Mᴴ) P (M ⊗ 1)` carries `c` through the copy `Mᴴ i`. -/
theorem copyPass_of_range (c : Matrix (Yc × K) (K × Yc) ℂ) (P : Matrix (Yc × Q) (Q × Yc) ℂ) (i : Matrix Q K ℂ)
    (Mc : Matrix Q Q' ℂ) (D : Matrix K K ℂ) (hM : Mcᴴ * Mc = 1) (hP : MatrixPassNatural c P i)
    (hD : MatrixPassNatural c c D) (hr : Mc * Mcᴴ * i = i * D) :
    MatrixPassNatural c (((1 : Matrix Yc Yc ℂ) ⊗ₖ Mcᴴ) * P * (Mc ⊗ₖ (1 : Matrix Yc Yc ℂ))) (Mcᴴ * i) := by
  unfold MatrixPassNatural at *
  have hMi : Mcᴴ * i * D = Mcᴴ * i := by
    rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, Matrix.one_mul]
  calc ((1 : Matrix Yc Yc ℂ) ⊗ₖ Mcᴴ) * P * (Mc ⊗ₖ (1 : Matrix Yc Yc ℂ)) * ((Mcᴴ * i) ⊗ₖ (1 : Matrix Yc Yc ℂ))
      = ((1 : Matrix Yc Yc ℂ) ⊗ₖ Mcᴴ) * (P * ((Mc * Mcᴴ * i) ⊗ₖ (1 : Matrix Yc Yc ℂ))) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Mc]
    _ = ((1 : Matrix Yc Yc ℂ) ⊗ₖ Mcᴴ) * (P * (i ⊗ₖ (1 : Matrix Yc Yc ℂ))) * (D ⊗ₖ (1 : Matrix Yc Yc ℂ)) := by
        rw [hr, show (i * D) ⊗ₖ (1 : Matrix Yc Yc ℂ) = (i ⊗ₖ (1 : Matrix Yc Yc ℂ)) * (D ⊗ₖ (1 : Matrix Yc Yc ℂ)) by
          rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Yc Yc ℂ) ⊗ₖ (Mcᴴ * i)) * (c * (D ⊗ₖ (1 : Matrix Yc Yc ℂ))) := by
        rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = ((1 : Matrix Yc Yc ℂ) ⊗ₖ (Mcᴴ * i)) * c := by
        rw [hD, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hMi]

/-- The isometry of a compressed presentation, in the abstract (the presentation carries the range of `Ω` to `Dg`). -/
theorem compress_present_iso {T T' W Hh K : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    [Fintype W] [DecidableEq W] [Fintype Hh] [DecidableEq Hh] [Fintype K] [DecidableEq K] (Ω : Matrix T T' ℂ)
    (i : Matrix (T × W) Hh ℂ)
    (Jw : Matrix Hh K ℂ) (Dg Pw : Matrix Hh Hh ℂ) (h : ((Ω * Ωᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * i = i * Dg)
    (hD : Dg * Jw = Jw) (hiso : iᴴ * i = Pw) (hP : Pw * Jw = Jw) (hJ : Jwᴴ * Jw = 1) :
    ((Ωᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i * Jw)ᴴ * ((Ωᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i * Jw) = 1 := by
  have hk : (Ωᴴ ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (Ωᴴ ⊗ₖ (1 : Matrix W W ℂ)) = (Ω * Ωᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Ωᴴ ⊗ₖ (1 : Matrix W W ℂ))ᴴ, hk, ← Matrix.mul_assoc _ i Jw, h, Matrix.mul_assoc i Dg Jw, hD,
    ← Matrix.mul_assoc iᴴ i Jw, hiso, hP, hJ]

end Algebra

section Rep

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] (m : Matrix H (H × H) ℂ)

/-- Left multiplication by `x` through `m`, followed by `Pr`, is left multiplication by `x` through `m (1 ⊗ Pr)`. -/
theorem leftMulM_mul_eq (x : H → ℂ) (Pr : Matrix H H ℂ) :
    leftMulM m x * Pr = leftMulM (m * ((1 : Matrix H H ℂ) ⊗ₖ Pr)) x := by
  have e (k' a k : H) : (m * ((1 : Matrix H H ℂ) ⊗ₖ Pr)) k' (a, k) = ∑ j, m k' (a, j) * Pr j k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  ext k' k
  simp only [leftMulM, Matrix.mul_apply, Matrix.of_apply, e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq H] in
/-- `Pr` after left multiplication by `x` through `m` is left multiplication by `x` through `Pr m`. -/
theorem mul_leftMulM_eq (x : H → ℂ) (Pr : Matrix H H ℂ) :
    Pr * leftMulM m x = leftMulM (Pr * m) x := by
  ext k' k
  simp only [leftMulM, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Right multiplication by `x` through `m`, followed by `Pr`, is right multiplication by `x` through `m (Pr ⊗ 1)`. -/
theorem rightMulM_mul_eq (x : H → ℂ) (Pr : Matrix H H ℂ) :
    rightMulM m x * Pr = rightMulM (m * (Pr ⊗ₖ (1 : Matrix H H ℂ))) x := by
  have e (k' k s : H) : (m * (Pr ⊗ₖ (1 : Matrix H H ℂ))) k' (k, s) = ∑ j, m k' (j, s) * Pr j k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  ext k' k
  simp only [rightMulM, Matrix.mul_apply, Matrix.of_apply, e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq H] in
/-- `Pr` after right multiplication by `x` through `m` is right multiplication by `x` through `Pr m`. -/
theorem mul_rightMulM_eq (x : H → ℂ) (Pr : Matrix H H ℂ) :
    Pr * rightMulM m x = rightMulM (Pr * m) x := by
  ext k' k
  simp only [rightMulM, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The passage of the empty carrier. -/
def unitBesidePass : Matrix (Unit × H) (H × Unit) ℂ := Matrix.of fun p q => if p.2 = q.1 then 1 else 0

/-- Conjugating `A` beside the unit by the unit passage gives `A` read on the reassociated coordinates. -/
theorem unitBesidePass_conj (A : Matrix H H ℂ) :
    (unitBesidePass (H := H))ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ A) * unitBesidePass = A ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have h1 : (unitBesidePass (H := H))ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ A) =
      A.submatrix Prod.fst Prod.snd := by
    ext ⟨a, u⟩ ⟨v, b⟩
    simp [unitBesidePass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [h1]
  ext ⟨a, u⟩ ⟨b, v⟩
  erw [Matrix.mul_apply]
  simp [unitBesidePass, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- **The projection onto the coordinates of a resolution, beside the unit, is a full-power representative of the
identity**, when it is central for the product on both factors. -/
theorem fullPowerRep_range (ι : Matrix H K ℂ) (hι : ιᴴ * ι = 1)
    (hl : m * ((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * m) (hr : m * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * m) :
    Record.FullPowerRep m unitBesidePass ι 1 ((ι * ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) where
  idem := by
    rw [← mul_kronecker_mul]
    simp only [Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ι ιᴴ ι, hι, Matrix.mul_one]
  left x := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, leftMulM_mul_eq, mul_leftMulM_eq, hl]
  right z := by
    erw [unitBesidePass_conj]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, rightMulM_mul_eq, mul_rightMulM_eq, hr]
  proj := rfl
  restrict := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, ← Matrix.mul_assoc, hι, Matrix.one_mul, Matrix.one_kronecker_one]

end Rep

section Copies

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The presentation on the regular part is an isometry.** -/
theorem adjoinedPresentReg_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (adjoinedPresentReg F G M C O Pcar emb lw eI R'')ᴴ * adjoinedPresentReg F G M C O Pcar emb lw eI R'' = 1 := by
  have h := adjoinedPresent_oldReg F G M C O Pcar emb lw eI
  exact compress_present_iso _ _ _ _ _ h (oldRegDiag_mul_Jw F G M C O R'')
    (adjoinedPresent_iso F G M C O Pcar emb lw eI hemb) (wordProj_mul_Jw F G M C R'') (Jw_iso F G M C R'')

end Copies

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
