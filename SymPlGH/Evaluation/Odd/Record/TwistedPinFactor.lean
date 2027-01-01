module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# A twisted pin is the product of the twisted right multiplications by its two images (Lemmas 15.17 and 13.19)

Lemma 15.17, Lemma 13.19 (the slot embedding `γ_x`), Lemma 13.27 (the slot permutations resolve
the frame; the slot action moves the images of the points).

When a pin is the frame product `L_(a_R) a_L` of two images (`Codes.FrameChain.frameChainOf_pairPinCol`), its twist by
a slot action `S` is read as the product of the right multiplications by the two twisted images,
`R(S (L_(a_R) a_L)) = R(S a_L) R(S a_R)` (`RecordDatum.rightMulM_slotAction_leftAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The twist of a frame product of two images is the product of the twisted right multiplications**:
`R(S (L_(a_R) a_L)) = R(S a_L) R(S a_R)`. -/
theorem rightMulM_slotAction_leftAction (laws : R.Laws) (g : R.Perms) {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    {η' : Matrix R.Reg Unit ℂ} (hF : SpecialDaggerFrobeniusMatrix m' η' 1)
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b)) (aR aL : Matrix R.Reg Unit ℂ) :
    rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ fun k => (frobeniusLeftAction m' aR * aL) k ()) =
      rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ fun k => aL k ()) *
        rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ fun k => aR k ()) := by
  have hVS : (R.slotAction g⁻¹).map L.complexEmbedding * (R.slotAction g).map L.complexEmbedding = 1 := by
    rw [← Matrix.map_mul, R.slotAction_inv_mul laws g, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [← R.slotAction_conj_rightMulM laws g hm]
  have hp : rightMulM m' (fun k => (frobeniusLeftAction m' aR * aL) k ()) =
      rightMulM m' (fun k => aL k ()) * rightMulM m' (fun k => aR k ()) := by
    have e1 : ∀ c : Matrix R.Reg Unit ℂ, rightMulM m' (fun k => c k ()) = frobRight m' c := by
      intro c
      ext i j
      rfl
    rw [e1, e1, e1, frobRight_mul hF]
  rw [hp]
  calc (R.slotAction g).map L.complexEmbedding * (rightMulM m' (fun k => aL k ()) * rightMulM m' (fun k => aR k ())) *
        (R.slotAction g⁻¹).map L.complexEmbedding
      = (R.slotAction g).map L.complexEmbedding * rightMulM m' (fun k => aL k ()) *
          ((R.slotAction g⁻¹).map L.complexEmbedding * (R.slotAction g).map L.complexEmbedding) *
          rightMulM m' (fun k => aR k ()) * (R.slotAction g⁻¹).map L.complexEmbedding := by
        rw [hVS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
