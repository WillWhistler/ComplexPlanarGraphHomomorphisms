module

public import SymPlGH.Paper.Section15Lemma1572WholeListOldRange
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjection

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: the compressed passage through the presentation

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. Let `J = i Jw` present the regular frame
over the old slots with one pair for each new point (`adjoinedPresent`, `Jw`). A passage `K` of the adjoined frame
beside the cell word of the new points back through a carrier `Y`, which on the old regular range `ι′ ⊗ 1` is the
adjoint of the passage `presentedPass` of the presented coordinates, is carried by `J` to the adjoint of the passage
of the regular frame through the carrier: `(Jᴴ ⊗ 1) K (1 ⊗ J) = (p_W)ᴴ`.

* `presentJ_eq_iota_reg`: `J = (ι′ ⊗ 1) J_reg`, the presentation lying in the old regular range;
* `presentReg_iso`: `J_regᴴ J_reg = 1`;
* `presented_compress_adjoint`: **`(Jᴴ ⊗ 1) K (1 ⊗ J) = (p_W)ᴴ`**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 13.19, 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace FrameChainRange

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {k' : ℕ} (R'' : C.FrameResolution k') {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The presentation lies in the old regular range**: `J = (ι′ ⊗ 1) J_reg`, `J_reg = (ι′ᴴ ⊗ 1) J`. -/
theorem presentJ_eq_iota_reg :
    presentJ F G M C O Pcar emb lw eI R'' =
      (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' := by
  rw [presentJ, adjoinedPresentReg, Matrix.mul_assoc _ (adjoinedPresent F G M C O Pcar emb lw eI), ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact (present_oldReg_fix F G M C O Pcar emb lw eI R'').symm

/-- **`J_reg` is an isometry** when the isometries of the new codes are. -/
theorem presentReg_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (adjoinedPresentReg F G M C O Pcar emb lw eI R'')ᴴ * adjoinedPresentReg F G M C O Pcar emb lw eI R'' = 1 := by
  have hJ := presentJ_iso F G M C O Pcar emb lw eI R'' hemb
  rw [presentJ_eq_iota_reg, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _)ᴴ,
    conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, adjoinedIota_iso, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul] at hJ
  exact hJ

/-- **The presentation carries a passage that is `presentedPassᴴ` on the old regular range to the adjoint of the
passage of the regular frame** (paragraph *The projection rule with the larger numbering* of Lemma 15.67, the
compression by the realisations): `(Jᴴ ⊗ 1) K (1 ⊗ J) = (p_W)ᴴ`. -/
theorem presented_compress_adjoint (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (V : F.Carrier Y)
    (W : (F.toFrob.sum G M).Carrier Y) (hW : ∀ s, W.pass (Sum.inl s) = V.pass s)
    (Q : ∀ t, Matrix (Y × I t) (I t × Y) ℂ) (hT : ∀ t, MatrixPassNatural (W.pass (Sum.inr t)) (Q t) (emb t))
    (K : Matrix ((F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
        Fine.wordTy Yl (newCellWord F G M C lw)) × Y)
      (Y × (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
        Fine.wordTy Yl (newCellWord F G M C lw))) ℂ)
    (hK : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * K *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))) =
      (presentedPass F G M C O Pcar lw eI V Q)ᴴ) :
    ((presentJ F G M C O Pcar emb lw eI R'')ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K *
        ((1 : Matrix Y Y ℂ) ⊗ₖ presentJ F G M C O Pcar emb lw eI R'') =
      (R''.carrierPass W)ᴴ := by
  set Pr := adjoinedPresentReg F G M C O Pcar emb lw eI R'' with hPr
  set ιT := adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
    (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) with hιT
  have hιTh : ιTᴴ = (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) := by
    rw [hιT, conjTranspose_kronecker, conjTranspose_one]
  have hnat := presentedPass_natural F G M C O Pcar emb lw eI R'' V W hW Q hT
  unfold MatrixPassNatural at hnat
  have hadj := congrArg Matrix.conjTranspose hnat
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at hadj
  rw [presentJ_eq_iota_reg, ← hιT, conjTranspose_mul]
  have e1 : (Prᴴ * ιTᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) = (Prᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιTᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (1 : Matrix Y Y ℂ) ⊗ₖ (ιT * Pr) = ((1 : Matrix Y Y ℂ) ⊗ₖ ιT) * ((1 : Matrix Y Y ℂ) ⊗ₖ Pr) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2]
  calc (Prᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιTᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K *
        (((1 : Matrix Y Y ℂ) ⊗ₖ ιT) * ((1 : Matrix Y Y ℂ) ⊗ₖ Pr))
      = (Prᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιTᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ ιT)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ Pr) := by simp only [Matrix.mul_assoc]
    _ = (Prᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (presentedPass F G M C O Pcar lw eI V Q)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Pr) := by
        rw [hιTh, hK]
    _ = (R''.carrierPass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Prᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ Pr) := by rw [hadj]
    _ = (R''.carrierPass W)ᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPr,
          presentReg_iso F G M C O Pcar emb lw eI R'' hemb, Matrix.one_kronecker_one, Matrix.mul_one]

end FrameChainRange

end SymPlGH.Paper.Section15Steps
