module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Cut.CutCountRealize
public import SymPlGH.Evaluation.Odd.Record.ReaderCountPieces
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingRecord
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

/-!
# The realized left cut traces of the fused datum from the selected pieces (Lemma 15.17)

Lemma 15.17 (in the opening, the reader of a slot of a fused letter is the projection of
each `Y_(ij)` onto `S_i^v ⊗_(L_i) φ S_j`, the `Y_(ij)` with the middle positions summing to the opened pair),
Lemma 15.17 (the multiplicities of the selected pieces), Lemma 15.17 (the support of a reader is a central idempotent).

At the fused datum of charged data with readers of the fused pairs, the left cut trace of the reader `Θ_i` of a slot
of a fused letter is that of its opened reader `∑_λ R(img i λ) ⊗ act λ` on the opened pair word
(`trace_ocut_jpoints`). If an isometry
carries the opened pair word into blocks, the left cuts and `Θ_i` to block-diagonal maps, and every block is a selected
piece with the multiplicities of Lemma 15.17 (`PieceLeftData`), the left counts of `Θ_i` are `d_B p_α n_α²`
(`count_left_of_pieceData`); with a `0/1` support in the record field this realizes every left cut trace
(`leftCutRealization_of_pieces`), the left half of the premise of `fusedSlotCounts_of_realized`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open scoped Notation.I

include E in
/-- **The reference of the fused datum has a block**: its unit, the sum of the diagonal matrix units, is nonzero. -/
theorem refUnits_blocks_pos : 0 < X.refUnits.blocks := by
  rcases Nat.eq_zero_or_pos X.refUnits.blocks with h | h
  · have hk := RecordDatum.rdim_pos (I).datum (I).laws
    have hu : X.complexDataK.unit = 0 := by
      rw [← X.refUnits.unit_sum]
      exact Finset.sum_eq_zero fun b _ => absurd b.isLt (by omega)
    have e := X.claws.unit_mul ⟨0, hk⟩ ⟨0, hk⟩
    simp only [hu, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ite_true] at e
    exact absurd e zero_ne_one
  · exact h

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
