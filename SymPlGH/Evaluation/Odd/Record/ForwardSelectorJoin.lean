module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotSelectorSplit
public import SymPlGH.Evaluation.Odd.Record.RightImageMiddle
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCupDual

/-!
# The right image of a block from the forward comparison at a slot (Lemma 15.17)

See Lemma 15.17.

From the single forward comparison of the passed centre action with the split comparison action, the right image
of a block is the left multiplication by the slot selector of the dual reading (`right_image_of_forward_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.Evaluation.Odd.Codes
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {C : FrobCodeFamily σ}
  {Cd : C.Coords} {n : ℕ} (R : Cd.FrameResolution n)
  {s t : σ} (i : Fin (Fintype.card (Cd.X s))) (j : Fin (Fintype.card (Cd.X t)))
  {Y W Q T : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 1500000 in
/-- The right image of a block from the forward comparison at a slot: the right cut by the block `K` acts on `V` as
left multiplication by the centre selector of the dual read of the forward comparison `f`. -/
theorem right_image_of_forward_slot (hP : ∀ l, (C.code l).P = 1)
    (P : RefPassage (Fin n) Y ℂ) (A₁ : C.Carrier Y)
    (p : Matrix Q ((C.code s).H × Q) ℂ) (hp : (C.code s).PlaceAction p) (e : (Y × W) ≃ Q)
    (f : Matrix (C.code s).H (C.code t).H ℂ)
    (hf : ∀ l, MatrixPassNatural (C.T t l) (C.T s l) f)
    (F : T → Matrix (Fin n) (Fin n) ℂ) (o : T) (a : ℂ)
    (B K : Matrix (Fin n × W) (Fin n × W) ℂ)
    (N : (C.code t).H → T → Matrix W W ℂ) (M : (C.code t).H → Matrix W W ℂ)
    (U : Matrix (Y × W) (Y × W) ℂ)
    (Θ V : Matrix (Fin n × (Y × W)) (Fin n × (Y × W)) ℂ)
    (ho : ∀ r, F o * F r = if r = o then F o else 0)
    (hB : B = a • (F o ⊗ₖ (1 : Matrix W W ℂ)))
    (hK : K = ∑ r, ∑ h, (F r * rightMulM R.toSlotFrame.mul (R.copyImage t j h)) ⊗ₖ N h r)
    (hm : ∀ h, RecordDatum.rightCutMat P (rightMulM R.toSlotFrame.mul (R.copyImage t j h)) =
      ∑ l, rightMulM R.toSlotFrame.mul (R.copyImage t j l) ⊗ₖ (passageBlock (A₁.pass t) h l)ᴴ)
    (hN : ∀ h, N h o = ∑ b, (C.code t).cup h b • M b)
    (hF : ∀ m, (∑ b, passageBlock (A₁.pass t) b m ⊗ₖ M b) * U =
       U * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p e) c))
    (hD : (actionReader R.toSlotFrame.mul (R.copyImage s i) (fun b => (placeSlice p b)ᴴ)).submatrix
      (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e) * Θ = Θ)
    (hc : ∀ z, RecordDatum.rightCutOp P B * (leftMulM R.toSlotFrame.mul z ⊗ₖ (1 : Matrix (Y × W) (Y × W) ℂ)) =
      (leftMulM R.toSlotFrame.mul z ⊗ₖ (1 : Matrix (Y × W) (Y × W) ℂ)) * RecordDatum.rightCutOp P B)
    (hV : V = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ U) * Θ)
    (h0 : RecordDatum.rightCutOp P B * V = V)
    (h1 : RecordDatum.rightCutOp P B * (RecordDatum.rightCutOp P K * V) = RecordDatum.rightCutOp P K * V) :
    RecordDatum.rightCutOp P K * V =
      (leftMulM R.toSlotFrame.mul (CentreSelector.g R i j (BentCup.dualRead (C.code s) (C.code t) f)) ⊗ₖ
        (1 : Matrix (Y × W) (Y × W) ℂ)) * V := by
  let fd := BentCup.dualRead (C.code s) (C.code t) f
  have hd : ∀ l, MatrixPassNatural (C.T s l) (C.T t l) fdᴴ :=
    fun l => BentCup.dualRead_adj_nat (C.laws t l) (C.laws s l) (hf l)
  have hg := CentreSelector.slot_selector_split R i j hP p hp e fd hd
  have hs := BentCup.hs_of_forward (C.code s) (C.code t) (passageBlock (A₁.pass t)) M
    (fun h => N h o) (A₁.laws t).cup_adj_blocks hN (CentreSelector.splitPlace p e)
    (CentreSelector.splitPlace_laws hp e) U f hF
  exact RecordDatum.right_image_of_middle P F (fun h => rightMulM R.toSlotFrame.mul (R.copyImage t j h))
    (passageBlock (A₁.pass t)) N o a B K U (fun l => ∑ c, fd c l • placeSlice (CentreSelector.splitPlace p e) c)
    _ Θ _ ho hB hK hm hs hD hg (hc _) V hV h0 h1

end SymPlGH.Evaluation.Odd.Record
