module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral

/-!
# The slot images of a literally passing column are scalars on the blocks (Lemmas 15.17 and 13.19)

Lemma 15.17 (the centre labels are central in the opening), Lemma 13.19 (the slot
images generate the reference).

A column `v` of the code of a sort, kept by its projection and passed literally by every crossing of the family, has
a central slot image `γ_x(v)` at every slot (`slotImg_central`). A central vector of the frame is a block sum
(`rightMulM_eq_blockSum_of_central`), so against each block unit `E_α R(γ_x(v)) = c E_α`
(`ResolvedChargedData.blockE_mul_slotImg_of_passLitM`). No idempotence of `v` is used: this is the premise `hZsc`
of `habsL_of_positions` for the character columns of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  {R : C.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (C.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)

/-- A block unit times a block sum. -/
theorem blockE_mul_blockSum (c : Fin X.refUnits.blocks → ℂ) (α : Fin X.refUnits.blocks) :
    X.blockE α * (∑ β, c β • X.blockE β) = c α • X.blockE α := by
  rw [Matrix.mul_sum, Finset.sum_eq_single α (fun β _ hb => by
    rw [Matrix.mul_smul, X.blockE_mul, ite_eq_right_iff.2 (fun h => absurd h.symm hb), smul_zero])
    (fun h => absurd (Finset.mem_univ α) h), Matrix.mul_smul, X.blockE_mul]
  simp only [ite_true]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
