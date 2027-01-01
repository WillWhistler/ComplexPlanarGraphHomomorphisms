module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorCable

/-!
# Reference factors of a piece moved through a host word (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

A central element passing the letters of a word commutes with its passage on the right as on the left
(`RecordDatum.slotComm_rightMul_of_letterCentralOn`), which is the premise of the moves of the images through the wire
pairs of the host. Moves through a word carry over to an equal word, the moving matrices reindexed along the words
(`RecordDatum.rightCutMat_moves_of_word_eq`). In `ℂ`, the right multiplication by `c h` is the complex right
multiplication by the product of the images (`RecordDatum.rightMul_prod_map`), and a central `c` gives equal complex left
and right multiplications (`RecordDatum.leftMulM_eq_rightMulM_of_central`): the forms of the reference factors and of
the centrality used by the crossing of pins with the factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A central element passing the letters of a word commutes with its passage by right multiplication.** -/
theorem slotComm_rightMul_of_letterCentralOn {ls : Set (Fin R.letters)} {z : R.Reg → L.K}
    (hz : R.LetterCentralOn laws ls z) (w : List (Fin R.letters)) (hw : ∀ b ∈ w, b ∈ ls) :
    R.SlotComm (wordPassage (R.refPassage laws) w) (R.rightMul z) := by
  have h := slotComm_word_of_letterCentral hz w hw
  rwa [show R.leftMul z = R.rightMul z from hz.1] at h

/-- **Moves through a word carry over to an equal word**, the moving matrices reindexed along the words. -/
theorem rightCutMat_moves_of_word_eq {h h' : List (Fin R.letters)} (hh : h = h') {Λ : Type} [Fintype Λ]
    (A : Λ → Matrix R.Reg R.Reg ℂ) (B : Λ → Λ → Matrix (WordIdx R.letterDim h') (WordIdx R.letterDim h') ℂ)
    (hB : ∀ x, rightCutMat (R.wordPassC laws h') (A x) = ∑ z, A z ⊗ₖ B z x) (x : Λ) :
    rightCutMat (R.wordPassC laws h) (A x) =
      ∑ z, A z ⊗ₖ (B z x).submatrix (Equiv.cast (congrArg (WordIdx R.letterDim) hh))
        (Equiv.cast (congrArg (WordIdx R.letterDim) hh)) := by
  subst hh
  simpa using hB x

/-- **The right multiplication by a product, read in `ℂ`.** -/
theorem rightMul_prod_map {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) (c h : R.Reg → L.K) :
    (R.rightMul (R.prod c h)).map L.complexEmbedding =
      rightMulM m (fun t => ∑ a, ∑ b, m t (a, b) * L.complexEmbedding (c a) * L.complexEmbedding (h b)) := by
  ext p q
  simp only [Matrix.map_apply, RecordDatum.rightMul, RecordDatum.prod, rightMulM, Matrix.of_apply, map_sum, map_mul,
    hm]

/-- **A central element has equal left and right multiplications in `ℂ`.** -/
theorem leftMulM_eq_rightMulM_of_central {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) {c : R.Reg → L.K} (hc : R.IsCentral c) :
    leftMulM m (fun t => L.complexEmbedding (c t)) = rightMulM m (fun t => L.complexEmbedding (c t)) := by
  ext p q
  have e := congrArg (fun M : Matrix R.Reg R.Reg L.K => L.complexEmbedding (M p q)) hc
  simp only [RecordDatum.leftMul, RecordDatum.rightMul, Matrix.of_apply, map_sum, map_mul, hm] at e
  simpa only [leftMulM, rightMulM, Matrix.of_apply] using e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
