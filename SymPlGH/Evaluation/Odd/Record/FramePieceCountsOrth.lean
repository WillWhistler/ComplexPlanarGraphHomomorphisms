module

public import SymPlGH.Evaluation.Odd.Record.FrameCompositeCounts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockUnitsRange
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit
public import SymPlGH.Evaluation.Odd.Record.PassedBlockRight
public import SymPlGH.Evaluation.Odd.Record.ReferenceAutBlocks
public import SymPlGH.Evaluation.Odd.Record.Words
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The head pieces have the counts `d_B` from orthogonality in the frame (Section 15)

Lemma 15.17 (the head pieces `E_c Θ_i`: commuting orthogonal projections in the frame,
summing to the identity; the counts of a selected piece against the block units), Lemma 13.1 (the
powers rule), Lemma 13.19 (the opened readers at the places are orthogonal projections summing to the
identity).

For any head cuts the pieces `Π_(i, c) = E_c Θ_i` are self-adjoint orthogonal idempotents summing to `1`
(`ExtendedReaders.HeadCuts.piece_orth`), since the cuts and the opened readers are each such a family and commute.
The block units `E_α ⊗ 1` are left multiplications, which commute with the cuts and the readers; so they commute with
the pieces, and a vanishing combination of the pieces cut by a block unit has no part at the pieces meeting it
(`indep_of_orth_comm`, from `orthCut_indep`). After the pair passage the same holds for `1 ⊗ E_α` when the passed
block unit `cᴴ (1 ⊗ E_α) c` commutes with the cuts and the readers. The supports, `0/1` combinations of block units,
lie in the field when the central idempotents come from the field. What is left of
`ExtendedReaders.HeadCuts.headPieces_countsAt_of_blocks` is the powers input (finitely many power rays of the Gram of
the cut pieces) and the per-block count (`ExtendedReaders.HeadCuts.headPieces_countsAt_of_orth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

open scoped Notation.WY Notation.Θ

/-- **The left multiplication by a block unit is a left multiplication of the frame.** -/
theorem blockE_eq_leftMulM (α : Fin X.refUnits.blocks) :
    X.blockE α = leftMulM X.mB (ComplexRecordData.blockUnit (C := X.complexDataK) X.refUnits α) := by
  ext i b
  simp only [ComplexRecordData.leftMul, leftMulM, Matrix.of_apply]
  rfl

/-- **The left multiplication by a block unit is self-adjoint**: the block unit is a central idempotent, fixed by
the star of the special dagger Frobenius reference. -/
theorem blockE_herm (α : Fin X.refUnits.blocks) : (X.blockE α)ᴴ = X.blockE α := by
  have laws := X.claws.to_reference_laws
  have e := ComplexRecordData.leftMul_star laws.specialDaggerFrobenius
    (ComplexRecordData.blockUnit X.refUnits α)
  rw [ComplexRecordData.star_of_central_idem laws.specialDaggerFrobenius laws
      (ComplexRecordData.blockUnit_central X.refUnits α)
      (by rw [ComplexRecordData.prod_blockUnit_blockUnit]; simp)] at e
  exact e.symm

/-- **The opened readers commute with the left multiplications.** -/
theorem legPairReader_leftComm (a : Fin 2) (i : Fin (E.rs a).n) (x : Fin X.base.rdim → ℂ) :
    (leftMulM X.mB x ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) * Θ a i = Θ a i * (leftMulM X.mB x ⊗ₖ
      (1 : Matrix (WY a) (WY a) ℂ)) := by
  let _ : ∀ t, Fintype (E.Λ a t) := E.fintypeΛ a
  exact finProdM_comm _ _ _ fun t => leftComm_of_left X.mB _ (fun r a' b z =>
    actionReader_left X.mB X.mB_assoc (E.img a t ((E.rs a).legs i t)) (E.act a t) r a' b z) x

namespace ExtendedReaders.HeadCuts

variable (H : E.HeadCuts)

/-- **The head pieces are orthogonal idempotents** (Lemmas 15.17 and 13.19). -/
theorem piece_orth (a : Fin 2) (p q : Fin (E.rs a).n × H.Cut a) :
    H.cut a p.2 * Θ a p.1 * (H.cut a q.2 * Θ a q.1) = if p = q then H.cut a p.2 * Θ a p.1 else 0 := by
  have e : H.cut a p.2 * Θ a p.1 * (H.cut a q.2 * Θ a q.1) =
      (H.cut a p.2 * H.cut a q.2) * (Θ a p.1 * Θ a q.1) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Θ a p.1), ← H.comm a q.2 p.1]
    simp only [Matrix.mul_assoc]
  rw [e, H.orth, E.orth]
  obtain ⟨i, c⟩ := p
  obtain ⟨i', c'⟩ := q
  by_cases hc : c = c' <;> by_cases hi : i = i' <;> simp [hc, hi]

/-- **The head pieces are self-adjoint.** -/
theorem piece_herm (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) :
    (H.cut a p.2 * Θ a p.1)ᴴ = H.cut a p.2 * Θ a p.1 := by
  rw [Matrix.conjTranspose_mul, E.herm, H.herm, H.comm]

/-- **The block units commute with the head pieces**: they are left multiplications. -/
theorem blockE_piece_comm (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) (α : Fin X.refUnits.blocks) :
    (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) * (H.cut a p.2 * Θ a p.1) =
      (H.cut a p.2 * Θ a p.1) * (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) := by
  rw [blockE_eq_leftMulM]
  exact mul_comm_of_comm _ _ _ (H.left a p.2 _) (legPairReader_leftComm a p.1 _)

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
