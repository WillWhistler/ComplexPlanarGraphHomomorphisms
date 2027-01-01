module

public import SymPlGH.Evaluation.Odd.Record.TermSlotMove
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# Slot actions conjugate right multiplications (Lemma 13.27)

Lemma 13.27 (the slot arrows act by conjugation with `α_g`), Lemma 13.27.

The slot action `α_g` is an algebra automorphism of the reference algebra, so conjugating a right multiplication by it
gives the right multiplication by the moved element, `α_g R'_b α_g⁻¹ = R'_(α_g b)`, for the complex image `m'` of the
product and any complex element `b` (`RecordDatum.slotAction_conj_frobRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **Slot actions conjugate right multiplications** (Lemma 13.27): `α_g R'_b α_g⁻¹ = R'_(α_g b)`. -/
theorem slotAction_conj_frobRight (laws : R.Laws) (g : R.Perms) {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b)) (b : Matrix R.Reg Unit ℂ) :
    (R.slotAction g).map L.complexEmbedding * frobRight m' b * (R.slotAction g⁻¹).map L.complexEmbedding =
      frobRight m' ((R.slotAction g).map L.complexEmbedding * b) := by
  have key : ∀ i t c, ∑ a, ∑ j, L.complexEmbedding (R.slotAction g i a) * m' a (j, t) *
      L.complexEmbedding (R.slotAction g⁻¹ j c) = ∑ s, m' i (c, s) * L.complexEmbedding (R.slotAction g s t) := by
    intro i t c
    have h := congrArg L.complexEmbedding (R.sum_slotAction_mul_inv laws g i t c)
    simpa only [map_sum, map_mul, hm] using h
  ext i c
  calc ((R.slotAction g).map L.complexEmbedding * frobRight m' b * (R.slotAction g⁻¹).map L.complexEmbedding) i c
      = ∑ t, (∑ a, ∑ j, L.complexEmbedding (R.slotAction g i a) * m' a (j, t) *
          L.complexEmbedding (R.slotAction g⁻¹ j c)) * b t () := by
        simp only [Matrix.mul_apply, Matrix.map_apply, frobRight, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ t, (∑ s, m' i (c, s) * L.complexEmbedding (R.slotAction g s t)) * b t () := by
        simp only [key]
    _ = frobRight m' ((R.slotAction g).map L.complexEmbedding * b) i c := by
        simp only [Matrix.mul_apply, Matrix.map_apply, frobRight, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- **Slot actions conjugate right multiplications**, on vectors: `α_g R'_w α_g⁻¹ = R'_(α_g w)`. -/
theorem slotAction_conj_rightMulM (laws : R.Laws) (g : R.Perms) {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b)) (w : R.Reg → ℂ) :
    (R.slotAction g).map L.complexEmbedding * rightMulM m' w * (R.slotAction g⁻¹).map L.complexEmbedding =
      rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ w) := by
  have e1 : rightMulM m' w = frobRight m' (Matrix.of fun k (_ : Unit) => w k) := rfl
  have e2 : rightMulM m' ((R.slotAction g).map L.complexEmbedding *ᵥ w) =
      frobRight m' ((R.slotAction g).map L.complexEmbedding * Matrix.of fun k (_ : Unit) => w k) := by
    ext i j
    simp [rightMulM, frobRight, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, e2, R.slotAction_conj_frobRight laws g hm]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
