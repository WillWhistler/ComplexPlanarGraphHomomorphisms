module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPieceCountsAt
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTraces
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTracesW
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral
public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Record.CoarseBlockTraces
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The traces of the head pieces at the cell from idempotent head columns and the centrality of the supports
(Lemma 15.17)

See Lemmas 15.17 and 13.19.

At the head slots the products of the point multiplications of the two COPY old codes are orthogonal idempotents
summing to `1` when the two old sorts cross literally. The left support `Σ_t O_t A_t` of a head piece with the left
weights is a `0/1` block mask once every head column of the weights is idempotent and the support commutes with the
right multiplications; likewise the carried support with the right weights and the left multiplications. With the
joint traces at a real scale `c`, `RNatCell.cellHeadPiece_traces_wt2` gives every head piece left and right traces
`c tr(Σ p_α E_α · Σ c_α E_α)` (`RNatCell.cellHeadPiece_traces_idem`), the block masks of the coarse traces
(`RNatCell.cellHeadPiece_masks_idem`) and the coarse traces `c tr E_α` at a block met
(`RNatCell.cellHeadPiece_coarse_idem`, from `HeadCuts.hcoarseL_of_masks_scale`); at the scale `c = d_B` the pieces have
the dimension counts `d_B` (`RNatCell.cellHeadPieceCounts_of_idem`). No mask of a single head or position is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ComplexRecordData (carriedFibre)
open scoped Kronecker

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {qP : ℕ} {Pq : Presentation qP qP} {Rp : ResiduePalette Pq} {Dq : FramedProductData Pq Rp} {per : ℕ}
  [NeZero per] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * per) (fun _ => qP)}
  {letterSort : Fin (2 * per) → σ}
  {lrd : (a : Fin (2 * per)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData Dq per Fr Lt letterSort lrd} {E : X.ExtendedReaders} (H : E.HeadCuts)

/-- **The coarse traces at a block from one `0/1` block mask per head piece, at any scale**
(Lemma 15.17): if the traces of every head piece against the block combinations are `c tr((Σ p_β E_β)(Σ c_β E_β))` for
a `0/1` mask `p`, then a head piece meeting `E_α ⊗ 1` has the trace `c tr E_α` there. -/
theorem hcoarseL_of_masks_scale (cw : ℂ)
    (hmask : ∀ a (p : Fin (E.rs a).n × H.Cut a), ∃ pl : Fin X.refUnits.blocks → ℂ, (∀ β, pl β = 0 ∨ pl β = 1) ∧
      ∀ cα : Fin X.refUnits.blocks → ℂ,
        ((∑ β, cα β • (X.blockE β ⊗ₖ
            (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ))) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace =
          cw * ((∑ β, pl β • X.blockE β) * ∑ β, cα β • X.blockE β).trace) :
    ∀ a (p : Fin (E.rs a).n × H.Cut a) α,
      (X.blockE α ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) ≠ 0 →
        ((X.blockE α ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          (H.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace =
          cw * (X.blockE α).trace := by
  intro a p α hne
  obtain ⟨pl, h01, htr⟩ := hmask a p
  have e := htr (Pi.single α (1 : ℂ))
  rw [X.single_blockE_kron α, X.blockSum_single pl α] at e
  exact trace_of_mask_of_ne_zero (blockE_kron_isOrthProjection a α) (H.piece_isOrthProjection a p)
    (H.blockE_piece_comm a p α) cw (pl α) (X.blockE α).trace (h01 α) e hne

end ResolvedChargedData.ExtendedReaders.HeadCuts

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
