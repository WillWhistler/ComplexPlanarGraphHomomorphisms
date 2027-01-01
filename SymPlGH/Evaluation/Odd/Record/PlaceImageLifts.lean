module

public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# Right multiplications by lifted images (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

The factors of the refined pieces are right multiplications `R(1 y)` in the record field by lifts `y` of images `v`
(images of points at slots, `FrameResolution.copyImage`). Through the embedding of the field they are the right
multiplications `rightMulM m v` by the images themselves, `m` the product read in `ℂ`
(`RecordDatum.rightMul_unit_map_eq_rightMulM`). So the relations of the images, orthogonal idempotents at one slot
(`rightMulM_copyImage_mul_same`) and commuting images of two codes crossing literally
(`rightMulM_copyImage_comm_of_literal`), hold for the lifted factors (`RecordDatum.liftedImages_orth`,
`RecordDatum.liftedImages_comm`): the inputs `ha`, `hb`, `hab` of the selection of the factors by the twisted pins.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **A right multiplication by a lift of an image is the right multiplication by the image**: from
`emb (R.mul i (a, b)) = m i (a, b)` and `emb (y t) = v t`, `R(1 y)` read in `ℂ` is `rightMulM m v`. -/
theorem rightMul_unit_map_eq_rightMulM {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) (y : R.Reg → L.K) (v : R.Reg → ℂ)
    (hy : ∀ t, L.complexEmbedding (y t) = v t) :
    (R.rightMul (R.prod R.unit y)).map L.complexEmbedding = rightMulM m v := by
  rw [prod_unit_left' R laws y]
  ext i a
  simp only [Matrix.map_apply, rightMul, rightMulM, Matrix.of_apply, map_sum, map_mul, hm, hy]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
