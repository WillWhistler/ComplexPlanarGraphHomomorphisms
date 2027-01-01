module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPairPass
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCodeCable
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeLiteral
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Evaluation.Odd.Record.CompJPointAction

/-!
# The passage of a sub-code through the pair of a fused letter is the compressed passage (Section 15)

Section 15.

For two families of opened codes and a code `t` whose half-passages in the second family are the compressions along
an isometry `v` of those in the first, kept by them, the passage of `t` through the pair word of a fused letter in the
second family is the compression of the one in the first (`openedNewCodes_pairPass_inr_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The passage of a sub-code through the pair of a fused letter is the compressed passage.** -/
theorem openedNewCodes_pairPass_inr_compress {τ : Type} [Fintype τ] [DecidableEq τ] (Dt Dt' : τ → OpenedCode S)
    (L : CrossLaws Dt) (L' : CrossLaws Dt') (j : Fin 2) (t : τ) (v : Matrix (Dt t).code.H (Dt' t).code.H ℂ)
    (hv : vᴴ * v = 1) (hV : ∀ m, (Dt' t).passV m = cabCompress v ((Dt t).passV m))
    (hW : ∀ m, (Dt' t).passW m = cabCompress v ((Dt t).passW m))
    (kV : ∀ m, MatrixPassNatural ((Dt t).passV m) ((Dt t).passV m) (v * vᴴ))
    (kW : ∀ m, MatrixPassNatural ((Dt t).passW m) ((Dt t).passW m) (v * vᴴ)) :
    (frobPairCarrier period (openedNewCodes Dt' L').V' (openedNewCodes Dt' L').W' j).pass (Sum.inr t) =
      cabCompress v ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr t)) := by
  have hsel : ∀ x hx, Charged.keptSel period (Dt' t).passV (Dt' t).passW x hx =
      cabCompress v (Charged.keptSel period (Dt t).passV (Dt t).passW x hx) := by
    intro x hx
    unfold Charged.keptSel
    split
    · exact hV _
    · exact hW _
  have ksel : ∀ x hx, MatrixPassNatural (Charged.keptSel period (Dt t).passV (Dt t).passW x hx)
      (Charged.keptSel period (Dt t).passV (Dt t).passW x hx) (v * vᴴ) := by
    intro x hx
    unfold Charged.keptSel
    split
    · exact kV _
    · exact kW _
  rw [openedNewCodes_pairPass_inr Dt' L', openedNewCodes_pairPass_inr Dt L, FrobCodeFamily.Carrier.unitC_pass,
    FrobCodeFamily.Carrier.unitC_pass, hsel, hsel]
  have eX := cabCompress_literal (X := Unit) v hv
  have kX := Codes.literal_passNatural (X := Unit) (v * vᴴ)
  have e2 := compressPass_successive (Charged.keptSel period (Dt t).passV (Dt t).passW _
    (Charged.isKeptD_pairDegV period (decide (j = 1)))) _ v hv kX
  have e1 := compressPass_successive (Charged.keptSel period (Dt t).passV (Dt t).passW _
    (Charged.isKeptD_pairDeg period (decide (j = 1)))) _ v hv
    ((ksel _ (Charged.isKeptD_pairDegV period (decide (j = 1)))).successiveCarrier kX)
  exact (e1.trans (congrArg (successiveCarrierPassage _) (e2.trans
    (congrArg (successiveCarrierPassage _) eX)))).symm

section Theta

variable {X H H' Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- A finite sum tensored with the identity is the sum of the tensors. -/
theorem sum_smul_kronecker_one_sub {ι : Type} [Fintype ι] (f : ι → Matrix Y₁ Y₁ ℂ) :
    (∑ i, f i) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) = ∑ i, f i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **The passed partition of a sub-code is the compressed one**: with the opening `emb v`, the passage compressed
along `v` and kept by it, `Θ'(x') = Σ_x v(x, x') Θ(x)`. -/
theorem refPassedPartition_compress (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (v : Matrix H H' ℂ) (hv : vᴴ * v = 1)
    (emb : Matrix X H ℂ) (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hk : ∀ b c, ∑ c₁, (v * vᴴ) c₁ c • passageBlock S b c₁ = ∑ b₁, (v * vᴴ) b b₁ • passageBlock S b₁ c)
    (x' : H') :
    refPassedPartition (cabCompress v S) id (middleAction (emb * v) Act) x' =
      ∑ x, v x x' • refPassedPartition S id (middleAction emb Act) x := by
  have hmid : ∀ l', middleAction (emb * v) Act l' = ∑ l, v l l' • middleAction emb Act l := by
    intro l'
    simp only [middleAction, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have hvv : ∀ c₁, ∑ c, (v * vᴴ) c₁ c * v c x' = v c₁ x' := by
    intro c₁
    have h := congrFun (congrFun (show v * vᴴ * v = v by rw [Matrix.mul_assoc, hv, Matrix.mul_one]) c₁) x'
    rw [Matrix.mul_apply] at h
    exact h
  -- the block of the compressed passage read against `v` at `x'`
  have hB : ∀ l, ∑ l', v l l' • passageBlock (cabCompress v S) l' x' = ∑ c, v c x' • passageBlock S l c := by
    intro l
    have e1 : ∑ l', v l l' • passageBlock (cabCompress v S) l' x' =
        ∑ a, ∑ c, ((v * vᴴ) l a * v c x') • passageBlock S a c := by
      simp only [passageBlock_cabCompress, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul, Matrix.mul_apply, Finset.sum_mul]
      refine congrArg (fun t => t • _) ?_
      exact Finset.sum_congr rfl fun l' _ => by rw [Matrix.conjTranspose_apply]; ring
    rw [e1, Finset.sum_comm]
    calc ∑ c, ∑ a, ((v * vᴴ) l a * v c x') • passageBlock S a c
        = ∑ c, v c x' • ∑ c₁, (v * vᴴ) c₁ c • passageBlock S l c₁ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hk l c, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
      _ = ∑ c₁, (∑ c, (v * vᴴ) c₁ c * v c x') • passageBlock S l c₁ := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
      _ = ∑ c, v c x' • passageBlock S l c := by
          exact Finset.sum_congr rfl fun c₁ _ => by rw [hvv]
  unfold refPassedPartition
  simp only [id, hmid, Finset.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  calc ∑ l, ∑ l', v l l' • (middleAction emb Act l * (passageBlock (cabCompress v S) l' x' ⊗ₖ 1))
      = ∑ l, middleAction emb Act l * ((∑ l', v l l' • passageBlock (cabCompress v S) l' x') ⊗ₖ
          (1 : Matrix Y₂ Y₂ ℂ)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sum_smul_kronecker_one_sub, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun l' _ => by rw [Matrix.smul_kronecker, Matrix.mul_smul]
    _ = ∑ l, middleAction emb Act l * ((∑ c, v c x' • passageBlock S l c) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hB]
    _ = ∑ x, v x x' • ∑ l, middleAction emb Act l * (passageBlock S l x ⊗ₖ 1) := by
        simp only [sum_smul_kronecker_one_sub, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]

end Theta

end SymPlGH.Evaluation.Odd.Record
