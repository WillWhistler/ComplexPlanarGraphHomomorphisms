module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPiecePinnedReading
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.ReaderCopyNonzero
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The places of a live slot piece at the twisted pins of its own vacuum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The reader of a refined slot piece is its head cut times the reader of its slot (`unitValC_refinedReader_slot`), so at
a live piece, whose reader the corner does not cut to zero, the head cut is nonzero (`headCut_ne_zero_of_live`). Every
decomposition `D^L_(i_L) D^R_(i_R) D^Z_x` of a nonzero head cut has the place pair `vSel` of the piece (`vSel_eq`), and
the shift of a place pair puts the twisted pins at its places (`cellPlace_shift`). So the old places of a live slot
piece are the frame points of the last two slots moved by the shift of its vacuum
(`RNatCell.HeadsAtOpened.sandwichPlaces_vSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

open scoped Notation.Er Notation.Ib_Wb_etc Notation.i₀ Notation.HA_SL_etc Notation.HZ Notation.aY_bY_etc

private theorem submatrix_mul_eq_zero {m n o m' o' : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n o ℂ)
    (e : m' → m) (f : o' → o) (h : A = 0) : (A * B).submatrix e f = 0 := by
  subst h
  ext i j
  simp

/-- **The head cut of a live slot piece is nonzero** (Lemma 15.17): the reader of the refined piece is the head cut
times the reader of its slot. -/
theorem headCut_ne_zero_of_live (c₀ : (Rb).Reg → X.L.K) (hc₀ : (Rb).IsCentral c₀)
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    (ha : RecordDatum.ocut (Rb) c₀ (RecordDatum.wireSmReader (Wb) (Ib).laws p) ≠ 0) :
    H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 ≠ 0 := by
  intro h0
  apply RecordDatum.unitValC_ocut_ne_zero (laws := lawsb) hc₀ (RecordDatum.obimod_wireSmReader (Ib).laws (hWb) p) ha
  have e1 := RecordDatum.unitValC_ocut (laws := lawsb) c₀ (RecordDatum.wireSmReader (Wb) (Ib).laws p)
  have e2 := ExtendedReaders.HeadCuts.unitValC_refinedReader_slot H HL LR p s hp hs
  rw [submatrix_mul_eq_zero _ _ _ _ h0] at e2
  rw [e2] at e1
  exact e1.trans (Matrix.mul_zero _)

/-- **The old places of a live slot piece are at the twisted pins of its vacuum** (Lemmas 15.16 and 15.17): for every
decomposition of the head cut of a live slot piece into place cuts, its places of the two old codes are the frame points
of the last two slots moved by the shift of the vacuum `vSel c₀ p` of the piece. -/
theorem sandwichPlaces_vSel (h : cell.HeadsAtOpened rfl R' X E H HL LR) (c₀ : (Rb).Reg → X.L.K)
    (hc₀ : (Rb).IsCentral c₀) (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    (ha : RecordDatum.ocut (Rb) c₀ (RecordDatum.wireSmReader (Wb) (Ib).laws p) ≠ 0) :
    SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) p s hs
      ((RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).shift (vSel cell H HL LR c₀ p)) := by
  intro ρZ iL iR x hc
  rw [vSel_eq h c₀ p s hp hs ρZ iL iR x hc (headCut_ne_zero_of_live c₀ hc₀ p s hp hs ha)]
  have e := cellPlace_shift (cell := cell) (H := H) (HL := HL) (LR := LR) (iL, iR)
  exact ⟨e.1.symm, e.2.symm⟩

end RNatCell.HeadsAtOpened

end SymPlGH.Evaluation.Odd.Record
