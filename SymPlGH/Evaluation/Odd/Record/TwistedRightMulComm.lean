module

public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRangeReading
public import SymPlGH.Evaluation.Odd.Record.Loop

/-!
# A twisted right multiplication commutes with the left multiplication by a central element (Section 15)

Lemmas 13.27 and 15.17 (the data at a position are the slot twists of the
data at the base).

The slot action is an algebra automorphism, so the twist of a right multiplication is the right multiplication by the
twisted element, `α_g R_γ α_g⁻¹ = R_(α_g γ)` (`RecordDatum.slotAction_rightMul_conj`), and it commutes with the left
multiplication by a central element (`RecordDatum.twisted_rightMul_comm_leftMulC`): the premise `hLR` of the landing of
a block on a refined piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
include laws

/-- **The twist of a right multiplication is the right multiplication by the twisted element.** -/
theorem slotAction_rightMul_conj (g : R.Perms) (γ : R.Reg → L.K) :
    R.slotAction g * R.rightMul γ * R.slotAction g⁻¹ = R.rightMul (R.slotAction g *ᵥ γ) := by
  have h := R.slotAction_rightMul laws g γ
  rw [rightMul_eq_rightMulR, rightMul_eq_rightMulR] at h
  rw [h, Matrix.mul_assoc, R.slotAction_mul_inv laws, Matrix.mul_one]

/-- **A twisted right multiplication commutes with the left multiplication by a central element** (the premise `hLR`
of `land_of_pinnedCopy`). -/
theorem twisted_rightMul_comm_leftMulC (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z) (γ : R.Reg → L.K) :
    ((R.slotAction g).map L.complexEmbedding * (R.rightMul γ).map L.complexEmbedding *
        (R.slotAction g⁻¹).map L.complexEmbedding) * R.leftMulC z =
      R.leftMulC z * ((R.slotAction g).map L.complexEmbedding * (R.rightMul γ).map L.complexEmbedding *
        (R.slotAction g⁻¹).map L.complexEmbedding) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, slotAction_rightMul_conj laws g γ]
  exact rightMulC_comm_leftMulC laws hz _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
