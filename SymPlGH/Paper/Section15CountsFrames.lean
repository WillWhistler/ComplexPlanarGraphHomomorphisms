module

public import SymPlGH.Paper.Section15CountsLemma

/-!
# Lemma 15.69: the frames at which the partial traces of the pieces are read exist

The partial traces of a piece are realisable central projections of the algebra of numberings: they are read at a
record frame over a field. At every cell, at the cross laws of its codes, for every finite set `Zc` of algebraic
numbers at the frames and every resolution of the regular frame with algebraic coordinates, there is an action `J` of
the two structures of piece labels by the scaled legs of the cell and a charged datum over the frame whose field holds
the readers of `J`, the entries of the head cuts at the copied points and the numbers of `Zc`, and whose fused datum
reads its central idempotents from the field (`cellsJ_countFrames`); with the counts of the head pieces at every such
frame (`cellsJFrameCounts_realised`).

Paper: Lemma 15.69.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open PlanarCounting.Statement SymPlGH.Statement
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Even.Record (pointReaders)

set_option quotPrecheck false
open scoped SymPlGH.Notation.SCc SymPlGH.Notation.DtD
  SymPlGH.Notation.HWc SymPlGH.Notation.cSc
  SymPlGH.Notation.EX

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The frames of Lemma 15.69 exist**: at every cell, at the cross laws of its codes, for every finite set `Zc` of
algebraic numbers at the frames and every resolution `R'` of the regular frame with algebraic coordinates, there are an
action `J` of the structures of piece labels by the scaled legs of the cell and a charged datum `X` over the frame,
with the readers of `J` over its field and right linear, whose field holds the entries of the head cuts at the copied
points and the numbers of `Zc`, and whose fused datum reads its central idempotents from the field. -/
theorem cellsJ_countFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair)
    (cell : RNatCell S C finite)
    (Zc : ∀ (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ},
      Cd.FrameResolution k → Finset ℂ)
    (hZc : ∀ (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ}
      (R' : Cd.FrameResolution k), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) → ∀ z ∈ Zc Cd R', IsAlgebraic ℚ z)
    (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ}
    (R' : Cd.FrameResolution k) (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i)) :
    ∃ (J : OpenedCompReaders DtD (cellsJ_crossLaws C hs finite roots pair S cell) R')
      (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame
        (R'.carrierLetters (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).charged)
        (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).points R')
          ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).readers R')))
      (hmem : ∀ j (i : Fin (X.base.slots
          ((ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) j))) p q,
        X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
      (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell))
        (Λ := ResolvedChargedData.ΛJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) X.imgJ (X.actJ J)),
      J.ρ = openedPointAction DtD (cellsJ_crossLaws C hs finite roots pair S cell)
        (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
          cell.cellLegsAct DtD cell.jHostChartW HWc j x) ∧
      (∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := DtD) (L := cellsJ_crossLaws C hs finite roots pair S cell)
        R' (copiedPt S), z ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range) ∧
      (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
        (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws := by
  have hFr := R'.toSlotFrame_algebraic
    (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family_algebraic hι
  let Np := cellPlacement cell DtD (cellsJ_crossLaws C hs finite roots pair S cell)
  obtain ⟨X, -, -, -, -, -, -, -, -, -, hidems, hmem, -, -, -, hZm⟩ :=
    Np.exists_fusedRecord_readers_le_extra cell.xfer cell.roots C cell.conj cell.keep finite cell.O cell.algebraic
      Cd R' (cellsJReaders C hs finite roots pair S cell R').1.toOpenedCompReaders hι
      (frameAvailable_unit R'.toSlotFrame ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct_unit
        Cd R' (local_emptyWire cell.xfer S.charts cell.roots C cell.conj cell.keep)))
      (R'.toSlotFrame.unit_ne_zero R'.pos) hFr.unit
      (ResolvedChargedData.headCutEntriesAt (Dt := DtD) (L := cellsJ_crossLaws C hs finite roots pair S cell)
        R' (copiedPt S) ∪ Zc Cd R')
      (fun z hz => (Finset.mem_union.mp hz).elim (ResolvedChargedData.headCutEntriesAt_algebraic R' (copiedPt S) hι z)
        (hZc Cd R' hι z))
  exact ⟨(cellsJReaders C hs finite roots pair S cell R').1.toOpenedCompReaders, X, hmem,
    (cellsJReaders C hs finite roots pair S cell R').2.1 X, rfl, fun z hz => hZm z (Finset.mem_union_left _ hz),
    fun z hz => hZm z (Finset.mem_union_right _ hz), fun a h => hidems a h⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.69**, the partial traces of the pieces, with their frames: at every cell, at the cross laws of its
codes, there is a finite set `Zc` of algebraic numbers at the frames such that (a) at every frame whose field holds the
readers of an action `J` of the structures of piece labels by the scaled legs of the cell, the entries of the head
cuts at the copied points and the numbers of `Zc`, and whose fused datum reads its central idempotents from the field,
both partial traces of every head piece are `d` times central projections, its two end projections (the head cuts,
refined at the copied points by the action of the centre, have pieces with the counts `d`); and (b) at every
resolution of the regular frame with algebraic coordinates such a frame exists. -/
theorem cellsJFrameCounts_realised {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair)
    (cell : RNatCell S C finite) :
    ∃ Zc : ∀ (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ},
        Cd.FrameResolution k → Finset ℂ,
      (∀ (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ}
        (R' : Cd.FrameResolution k), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) → ∀ z ∈ Zc Cd R', IsAlgebraic ℚ z) ∧
      (∀ {Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords} {k : ℕ}
        (R' : Cd.FrameResolution k)
        (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame
          (R'.carrierLetters (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).charged)
          (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).letterSort
          (pointReaders R'.toSlotFrame ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).points R')
            ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).readers R')))
        (J : OpenedCompReaders DtD (cellsJ_crossLaws C hs finite roots pair S cell) R')
        (hmem : ∀ j (i : Fin (X.base.slots
            ((ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) j))) p q,
          X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
        (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell))
          (Λ := ResolvedChargedData.ΛJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) X.imgJ (X.actJ J)),
        (∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := DtD) (L := cellsJ_crossLaws C hs finite roots pair S cell)
          R' (copiedPt S), z ∈ X.L.complexEmbedding.range) →
        (∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range) →
        (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
          (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws →
        J.ρ = openedPointAction DtD (cellsJ_crossLaws C hs finite roots pair S cell)
          (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
            cell.cellLegsAct DtD cell.jHostChartW HWc j x) →
        ∃ (H : (EX).HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
          ((EX).headPieces H).CountsAt
            (cell.countScale : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).L.K) ∧
          cell.HeadsAtOpened rfl R' X (EX) H HL LR ∧
          cell.CentreCutsTurned (cellsJ_crossLaws C hs finite roots pair S cell) H ∧
          cell.CentreCutsTurnedComm (cellsJ_crossLaws C hs finite roots pair S cell) H) ∧
      ∀ (Cd : (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).family.Coords) {k : ℕ}
        (R' : Cd.FrameResolution k), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) →
        ∃ (J : OpenedCompReaders DtD (cellsJ_crossLaws C hs finite roots pair S cell) R')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame
            (R'.carrierLetters (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).charged)
            (openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).letterSort
            (pointReaders R'.toSlotFrame
              ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).points R')
              ((openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell)).readers R')))
          (hmem : ∀ j (i : Fin (X.base.slots
              ((ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight
            (ResolvedChargedData.srtJ (L := cellsJ_crossLaws C hs finite roots pair S cell))
            (Λ := ResolvedChargedData.ΛJ (L := cellsJ_crossLaws C hs finite roots pair S cell)) X.imgJ (X.actJ J)),
          J.ρ = openedPointAction DtD (cellsJ_crossLaws C hs finite roots pair S cell)
            (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
              cell.cellLegsAct DtD cell.jHostChartW HWc j x) ∧
          (∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := DtD)
            (L := cellsJ_crossLaws C hs finite roots pair S cell) R' (copiedPt S), z ∈ X.L.complexEmbedding.range) ∧
          (∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range) ∧
          (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
            (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws := by
  obtain ⟨Zc, hZc, hJc⟩ := SymPlGH.Assembly.Final.cellsJFrameCounts C hs finite roots pair S cell
    (cellsJ_crossLaws C hs finite roots pair S cell)
  exact ⟨Zc, hZc, hJc, fun Cd {_} R' hι => cellsJ_countFrames C hs finite roots pair S cell Zc hZc Cd R' hι⟩

end SymPlGH.Paper.Section15
