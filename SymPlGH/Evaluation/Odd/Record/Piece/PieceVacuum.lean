module

public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpenedParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameSlot
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOfPiece
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The vacuum of a selected piece: the place pair of its cut (Lemma 15.17)

Lemma 15.17 (the transported index is used at the far end of a passage).

The vacuum of a slot piece is the place pair `(i_L, i_R)` of the old sorts in the decomposition
`D^L_(i_L) D^R_(i_R) D^Z_x` of its head cut (`RNatCell.HeadsAtOpened.vSel`), chosen through `Classical.epsilon`, and the
base pair of the orbit when no decomposition exists; a genuine dual piece has the vacuum of the piece of its slot
(Lemma 15.17, `vSel_slotOfPiece`). At a live piece with a decomposition it
is that place pair whatever the decomposition (`RNatCell.HeadsAtOpened.vSel_eq`, by `cut_places_unique`), so the type of
a piece chosen at `vSel` puts the twisted pins at the piece's own places (`cellPlace_shift`).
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

namespace RecordDatum

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} (R₀ : RecordDatum L₀)

/-- **A slot piece is the piece of its slot.** -/
theorem slotOfPiece_of_inl {p : Fin R₀.slotMatePieces} {s : R₀.SlotPiece} (hp : R₀.slotMateEquiv.symm p = Sum.inl s) :
    R₀.slotOfPiece p = p := by
  unfold slotOfPiece
  rw [hp]

/-- **The piece of the slot of the piece of a slot is itself.** -/
theorem slotOfPiece_slotOfPiece (p : Fin R₀.slotMatePieces) : R₀.slotOfPiece (R₀.slotOfPiece p) = R₀.slotOfPiece p := by
  rcases h : R₀.slotMateEquiv.symm p with s | ⟨b, j⟩
  · rw [R₀.slotOfPiece_of_inl h, R₀.slotOfPiece_of_inl h]
  · have e : R₀.slotOfPiece p = R₀.smPieceAt b (some j) := by
      unfold slotOfPiece
      rw [h]
    rw [e, R₀.slotOfPiece_pieceAt]

end RecordDatum

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

open scoped Notation.Er Notation.Ib_Wb_etc Notation.i₀ Notation.HA_SL_etc Notation.HZ Notation.aY_bY_etc

variable (H HL LR) in
/-- **The places of the cut of a slot piece**: the place pair of the old sorts of a decomposition of its head cut, the
base pair of the orbit when there is none. -/
noncomputable def piecePlaces (s : (Ib).datum.SlotPiece) :
    (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).V :=
  if hs : s.2.val < (Ib).datum.readerCount s.1 then
    @Classical.epsilon _ ⟨(RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).base⟩
      fun v : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) =>
        ∃ (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
          (HZ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
          (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
          H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 =
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) v.1 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) v.2 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x
  else (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).base

variable (cell H HL LR) in
/-- **The vacuum of a selected piece**: the places of the cut of the piece of its slot (a genuine dual piece is read
at the vacuum of the piece of its slot, Lemma 15.17). -/
noncomputable def vSel (_c₀ : (Rb).Reg → X.L.K)
    (p : Fin (Ib).datum.slotMatePieces) : (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).V :=
  Sum.elim (piecePlaces (cell := cell) H HL LR)
    (fun _ => (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).base)
    ((Ib).datum.slotMateEquiv.symm ((Ib).datum.slotOfPiece p))

variable (cell H HL LR) in
/-- **A piece and the piece of its slot have the same vacuum.** -/
theorem vSel_slotOfPiece (c₀ : (Rb).Reg → X.L.K) (p : Fin (Ib).datum.slotMatePieces) :
    vSel cell H HL LR c₀ ((Ib).datum.slotOfPiece p) = vSel cell H HL LR c₀ p := by
  unfold vSel
  rw [RecordDatum.slotOfPiece_slotOfPiece]

/-- **The vacuum of a live slot piece is the place pair of its cut**: for every decomposition
`D^L_(i_L) D^R_(i_R) D^Z_x` of a nonzero head cut, `vSel = (i_L, i_R)`. -/
theorem vSel_eq (h : cell.HeadsAtOpened rfl R' X E H HL LR) (c₀ : (Rb).Reg → X.L.K)
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (HZ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre)))
    (hc : H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x)
    (hne : H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 ≠ 0) :
    vSel cell H HL LR c₀ p =
      ((iL, iR) : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) := by
  have e1 : vSel cell H HL LR c₀ p = piecePlaces (cell := cell) H HL LR s :=
    congrArg (Sum.elim (piecePlaces (cell := cell) H HL LR)
      (fun _ => (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).base))
      ((congrArg (Ib).datum.slotMateEquiv.symm (RecordDatum.slotOfPiece_of_inl _ hp)).trans hp)
  rw [e1]
  unfold piecePlaces
  rw [dite_eq_left hs]
  have hspec := @Classical.epsilon_spec _
    (fun v : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) =>
        ∃ (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
          (HZ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
          (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
          H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 =
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) v.1 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) v.2 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x)
    ⟨(iL, iR), ρZ, x, hc⟩
  obtain ⟨ρZ', x', hc'⟩ := hspec
  have hu := RNatCell.HeadsAtOpened.cut_places_unique h s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 ρZ' ρZ _ iL _ iR
    x' x hc' hc hne
  exact Prod.ext hu.1 hu.2

end RNatCell.HeadsAtOpened

end SymPlGH.Evaluation.Odd.Record
