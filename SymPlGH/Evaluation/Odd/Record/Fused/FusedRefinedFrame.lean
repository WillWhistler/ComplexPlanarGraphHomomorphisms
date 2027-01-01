module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedRefinedInputs
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedReaderSlots

/-!
# The dimension counts of the refined readers

See Lemmas 15.17 and 13.19.

The refined fused datum (`HeadCuts.refinedInputs`) differs from the fused datum of the readers `Θ_i` only in its
readers, which are the pieces `E_c Θ_i` of the head cuts. Every refined fused letter has readers on a nonzero frame
(`HeadCuts.refined_readerCount_pos`), and the dimension counts of the refined readers (`SlotCountsAt`) are those of the
head pieces (`HeadCuts.refinedSlotCounts_of_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames RecordDatum

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

/-- **The dimension counts of the readers of record inputs** (Lemma 15.17): the reader of every letter has
left cut traces `d_B tr (L_P L_z)` and right cut traces `d_B tr (L_Q L_z)`, for central idempotents `P`, `Q` and every
central `z`. -/
def SlotCountsAt (dB : ℕ) (I : OddRecordInputs D period) : Prop :=
  ∀ (a : Fin I.datum.letters) (i : Fin (I.datum.readerCount a)),
    (∃ Pa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Pa ∧ ∀ z, I.datum.IsCentral z →
      Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (ocut I.datum z (oreader I.laws a i))) =
        (dB : I.L.K) * Matrix.trace (I.datum.leftMul Pa * I.datum.leftMul z)) ∧
    (∃ Qa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Qa ∧ ∀ z, I.datum.IsCentral z →
      Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (rcut I.laws z (oreader I.laws a i))) =
        (dB : I.L.K) * Matrix.trace (I.datum.leftMul Qa * I.datum.leftMul z))

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd}

namespace ExtendedReaders

variable {E : X.ExtendedReaders}

namespace HeadCuts

variable (H : E.HeadCuts) (HL : H.Legs)

/-- **Every refined fused letter has readers**: the slots of its sort and the cuts, which sum to one. -/
theorem refined_readerCount_pos (hk : 0 < k) (a : Fin 2) : 0 < (H.refinedInputs HL).datum.readerCount a := by
  show 0 < Fintype.card (Fin (E.rs a).n × H.Cut a)
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_pos (E.readerCount_pos hk a) ?_
  rcases Nat.eq_zero_or_pos (Fintype.card (H.Cut a)) with h0 | hpos
  · haveI := Fintype.card_eq_zero_iff.mp h0
    have e : ∑ c : H.Cut a, H.cut a c = 0 := Finset.sum_of_isEmpty _
    exact absurd ((H.sum a).symm.trans e) (X.one_ne_zero_opened hk a)
  · exact hpos

/-- The word reader of a refined fused letter is the piece read on the word of the letter. -/
theorem refined_wordReader (j : Fin 2) (i : Fin (Fintype.card (Fin (E.rs j).n × H.Cut j))) :
    (H.refinedInputs HL).datum.wordReader j i =
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letterWord j (H.pieceE j (H.pieceEquiv j i)) := by
  show (H.refinedInputs HL).datum.letterWord j ((H.refinedInputs HL).datum.reader j i) = _
  rw [H.refinedInputs_reader HL j i]
  rfl

/-- **The dimension counts of the refined readers from those of the head pieces** (Lemma 15.17): the
refined readers are the pieces. -/
theorem refinedSlotCounts_of_pieces {dB : ℕ} (h : (E.headPieces H).CountsAt (dB : X.L.K)) :
    SlotCountsAt dB (H.refinedInputs HL) := by
  intro a i
  obtain ⟨⟨P, hP, hl⟩, ⟨Q, hQ, hr⟩⟩ := h a (H.pieceEquiv a i)
  refine ⟨⟨P, hP, fun z hz => ?_⟩, ⟨Q, hQ, fun z hz => ?_⟩⟩
  · have e := hl z hz
    unfold oreader
    rw [H.refined_wordReader HL a i]
    exact e
  · have e := hr z hz
    unfold oreader
    rw [H.refined_wordReader HL a i]
    exact e

end HeadCuts

end ExtendedReaders

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
