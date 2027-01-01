module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedReaderSlots
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Every slot piece of the host of the cell lies at a letter with readers (Lemma 15.17)

Lemma 15.17 (the readers of a pair are the points of the opened `J`; the projections of the
distinct points sum to the identity on the pair).

A reading of the scalars summing to the unit (`∑ᵢ reading i · c₀ i = 1`) needs a coordinate of the regular frame, so
the frame is nonzero and every fused letter has a reader slot (`ResolvedChargedData.ExtendedReaders.readerCount_pos`).
Hence at an atom read as `1` every slot piece of the host of the cell lies at a letter with readers
(`RNatCell.slotPiece_lt_readerCount_of_reading`) and every piece is the piece of a reader slot or its genuine dual
(`RNatCell.piece_cases_of_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A reading summing to the unit has a coordinate.** -/
theorem nonempty_reg_of_reading {c : R.Reg → L.K} (h : ∑ i, R.reading i * c i = 1) : Nonempty R.Reg := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace RNatCell

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.Rb

/-- **At a reading summing to the unit every fused letter has a reader slot** (Lemma 15.17). -/
theorem readerCount_pos_of_reading {c₀ : (Rb).Reg → (Ib).L.K} (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (b : Fin (Ib).datum.letters) : 0 < (Ib).datum.readerCount b := by
  obtain ⟨i⟩ := RecordDatum.nonempty_reg_of_reading hζ
  have hk : 0 < k' := Fin.pos i
  exact (Eb).readerCount_pos hk b

/-- **At a reading summing to the unit every slot piece lies at a letter with readers** (Lemma 15.17). -/
theorem slotPiece_lt_readerCount_of_reading {c₀ : (Rb).Reg → (Ib).L.K} (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (s : (Ib).datum.SlotPiece) : s.2.val < (Ib).datum.readerCount s.1 :=
  s.2.isLt.trans_le (max_eq_right (Nat.succ_le_of_lt (readerCount_pos_of_reading hζ s.1))).le

/-- **At a reading summing to the unit every piece is the piece of a reader slot or its genuine dual**
(Section 15). -/
theorem piece_cases_of_reading {c₀ : (Rb).Reg → (Ib).L.K} (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (a : Fin (Ib).datum.slotMatePieces) :
    (∃ (s : (Ib).datum.SlotPiece) (_ : s.2.val < (Ib).datum.readerCount s.1),
      (Ib).datum.slotMateEquiv.symm a = Sum.inl s) ∨
    ∃ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
      (Ib).datum.slotMateEquiv.symm a = Sum.inr ⟨b, j⟩ ∧ a = (Ib).datum.smMateAt b j := by
  rcases h : (Ib).datum.slotMateEquiv.symm a with s | m
  · exact Or.inl ⟨s, slotPiece_lt_readerCount_of_reading hζ s, rfl⟩
  · refine Or.inr ⟨m.1, m.2, rfl, ?_⟩
    rw [RecordDatum.smMateAt, ← h, Equiv.apply_symm_apply]

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
