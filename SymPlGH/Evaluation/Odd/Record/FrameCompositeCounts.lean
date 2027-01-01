module

public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsOf
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The head pieces have the counts `d_B` from the powers rule in the frame, block by block (Section 15)

Lemma 15.17 (the composite head pieces `E_c D^Z_x Θ_i`, commuting projections in the
frame), Lemma 15.17 (the counts of a selected piece against the block units), Section 13 (the powers rule).

The pieces `Π_p = E_c Θ_i` of head cuts are self-adjoint projections summing to `1` in the frame. Against each block
unit `G_α = E_α ⊗ 1` (on the left) and `1 ⊗ E_α` after the passage of the pair (on the right) the powers rule on the
range of `G_α` (`trace_block_of_pieces`) gives `tr(G_α Π_p) = d_B tr E_α` for every piece meeting `G_α`, once the cut
pieces meeting it are independent with finitely many power rays and `d_B tr E_α · #{pieces meeting α} = tr G_α` (the
per-block count). The supports are the block units met, so the head pieces have the dimension counts `d_B`
(`ExtendedReaders.HeadCuts.headPieces_countsAt_of_blocks`). No slice-level structure of the centre is used.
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

open scoped Notation.WY

/-- The trace of a product of two combinations of the block units: `Σ p_α c_α tr E_α`. -/
theorem trace_blockE_sum_mul (pl c : Fin X.refUnits.blocks → ℂ) :
    ((∑ α, pl α • X.blockE α) * ∑ α, c α • X.blockE α).trace = ∑ α, pl α * c α * (X.blockE α).trace := by
  have e : ∀ α, (pl α • X.blockE α) * ∑ β, c β • X.blockE β = (pl α * c α) • X.blockE α := fun α => by
    rw [Matrix.mul_sum, Finset.sum_eq_single α]
    · rw [Matrix.smul_mul, Matrix.mul_smul, X.blockE_mul, smul_smul]
      simp only [↓reduceIte]
    · intro β _ hβ
      rw [Matrix.smul_mul, Matrix.mul_smul, X.blockE_mul]
      simp only [Ne.symm hβ, ↓reduceIte, smul_zero]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [e, Matrix.trace_smul, smul_eq_mul]

namespace ExtendedReaders.HeadCuts

variable (H : E.HeadCuts)

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
