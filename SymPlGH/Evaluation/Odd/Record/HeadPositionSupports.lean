module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral

/-!
# The supports of the head pieces with joint weights through the position columns (Lemma 15.17)

See Lemmas 15.17 and 13.19.

The joint weights of a head piece need not be one column common to all heads: a head sits at one position `s` of
the centre, and its weights are those of the position column `u_s` of the comparison code. In general the joint
weights factor through the position columns, `W(p, p', h) = Σ_s m_s(p, p') u_s(h)`, with a head column `m_s` per
position. The support of the piece in the frame is then `Σ_s H_s R(γ_i(u_s))` with `H_s` the image of the head
column `m_s` at the head slots (`openedSuppW₃_posCols`; carried: `carriedSuppW₃_posCols`).

When the slot images `R(γ_i(u_s))` are `0/1` block sums and `Σ_s u_s = η`, the position masks partition the
blocks; when moreover every head image `H_s` is a `0/1` block sum, the support is a `0/1` block sum, on the right
and on the left (`ResolvedChargedData.posSupp_blockMasks`). A head column that is a product of columns of the two
old codes has the product of their slot images as its image (`headImgR_prod`, `headImgL_prod`), a `0/1` block sum
when both slot images are (`ResolvedChargedData.headImg_blockMask_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record

section PosSupp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- The right multiplication is linear in the multiplier. -/
theorem rightMulM_sum_smul_pos {G ι : Type} [Fintype G] [Fintype ι] (m : Matrix G (G × G) ℂ) (c : ι → ℂ)
    (u : ι → G → ℂ) : rightMulM m (∑ h, c h • u h) = ∑ h, c h • rightMulM m (u h) := by
  ext a b
  simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The left multiplication is linear in the multiplier. -/
theorem leftMulM_sum_smul_pos {G ι : Type} [Fintype G] [Fintype ι] (m : Matrix G (G × G) ℂ) (c : ι → ℂ)
    (u : ι → G → ℂ) : leftMulM m (∑ h, c h • u h) = ∑ h, c h • leftMulM m (u h) := by
  ext a b
  simp only [leftMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {s₁ s₂ s₃ : σ} {Pt : Type} [Fintype Pt]

end PosSupp

section PosMask

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  {R : C.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (C.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData

end ResolvedChargedData

end PosMask

end SymPlGH.Evaluation.Odd.Record
