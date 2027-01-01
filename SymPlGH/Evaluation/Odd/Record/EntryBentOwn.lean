module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInputs
public import SymPlGH.Evaluation.Odd.Record.EntryBentMember
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell premises at the bend datum at the cell's own codes

See Section 15.

The placements of the codes of the verification component at a cell are those of the cell's own codes
(`RNatCodes.own`). So the cell premises with the positions and carriers at every corner and the projection rule on
the wire letters at every record frame (`RNatBentCells`) follow from the same at the placements of the cell's own
codes (`RNatBentCellsOwn`, `rnatBentCells_of_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

set_option hygiene false in
local notation "NpO" => cellPlacement cell (cellCodes cell Lc) L

set_option hygiene false in
local notation "EJ" => H.refinedExtended HL LR

open scoped RNatCell.Notation.NO_3

/-- **The cell premises at the cell's own codes** (Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24): at every
placement of the cell's own codes given at their left letters, with the comparison codes on the cut range and readers
`J` of the comparison codes at the places of every frame, at every record frame with head cuts of the readers of the
action of `J` at the copied points of the two old codes whose pieces have the dimension counts of the cell, at the
refined readers of the pieces, over whose field the frame chain, the residues and the resolution of the cell and the
entries of the code of the centre are defined, at its minimal available root and support record, cell premises at the
bend datum with the wire of the shore `false`, with positions and carriers at every atom of the scalars passing the
embedded letters read as
`1`, whose vacua satisfy the projection rule on the wire letters for the maps realized at the bend frame. -/
def RNatBentCellsOwn : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
        (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodesJ Lc →
        RNatCodes cell (NpO) →
        ∀ {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NO).charged)
            (NO).letterSort
            (pointReaders R'.toSlotFrame ((NO).points R') ((NO).readers R')))
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
              X.L.complexEmbedding.range)
          (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
          (HL : H.Legs) (LR : H.LegReads HL)
          (_hHA : cell.HeadsAtOpened rfl R' X
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
          (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
            (cell.hostDB : X.L.K))
          (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
          (_hrank : ∀ (t : (NO).τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
          (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd cell.O R').K)
          (_hO : MatOverL X.L cell.O.res.ι)
          (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
          (_hD : cell.OwnDiagIn Lc Cd X.L),
          ComplexRecordData.MinimalAvailableProj (C := X.complexData)
            (((NpO).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
          X.SupportRecord pair →
          ∃ B : RNatCell.BentCellPremises cell (NpO) R' X (EJ), B.CornerParts ∧
            B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
              ((NpO).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
                (adjoinWire_laws (X.fusedInputsSys (EJ).srt (EJ).rs (EJ).readerL (EJ).readerLaws).laws
                  (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
                    (X.fusedWire_lawsSys (EJ).srt (EJ).rs (EJ).readerL false))) f)

/-- **The cell premises at the cell's own codes with the member laws** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24): as `RNatBentCellsOwn`, with the member laws and the positions and carriers at the
members (`RNatBentCellsMem`). At every
placement of the cell's own codes given at their left letters, with the comparison codes on the cut range and readers
`J` of the comparison codes at the places of every frame, at every record frame with head cuts of the readers of the
action of `J` at the copied points of the two old codes whose pieces have the dimension counts of the cell, at the
refined readers of the pieces, over whose field the frame chain, the residues and the resolution of the cell and the
entries of the code of the centre are defined, at its minimal available root and support record, cell premises at the
bend datum with the wire of the shore `false`, with positions and carriers at every atom of the scalars passing the
embedded letters read as
`1`, whose vacua satisfy the projection rule on the wire letters for the maps realized at the bend frame. -/
def RNatBentCellsOwnMem : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
        (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodesJ Lc →
        RNatCodes cell (NpO) →
        ∀ {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NO).charged)
            (NO).letterSort
            (pointReaders R'.toSlotFrame ((NO).points R') ((NO).readers R')))
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
              X.L.complexEmbedding.range)
          (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
          (HL : H.Legs) (LR : H.LegReads HL)
          (_hHA : cell.HeadsAtOpened rfl R' X
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
          (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
            (cell.hostDB : X.L.K))
          (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
          (_hrank : ∀ (t : (NO).τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
          (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd cell.O R').K)
          (_hO : MatOverL X.L cell.O.res.ι)
          (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
          (_hD : cell.OwnDiagIn Lc Cd X.L),
          ComplexRecordData.MinimalAvailableProj (C := X.complexData)
            (((NpO).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
          X.SupportRecord pair →
          ∃ (B : RNatCell.BentCellPremises cell (NpO) R' X (EJ)) (Mb : _ → _ → Prop), RNatCell.MemberLaws R' X (EJ) Mb ∧
            B.MemberVacua Mb ∧ B.ClassMates Mb ∧ B.ClassReaders Mb ∧ B.ClassClosed Mb ∧
            B.MemberCover Mb ∧ B.MemberCoverRoot Mb ∧ B.ClassOrth Mb ∧ B.ClassScalar Mb ∧
            B.CornerPartsMem Mb ∧
            B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
              ((NpO).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
                (adjoinWire_laws (X.fusedInputsSys (EJ).srt (EJ).rs (EJ).readerL (EJ).readerLaws).laws
                  (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
                    (X.fusedWire_lawsSys (EJ).srt (EJ).rs (EJ).readerL false))) f) ∧
            RNatCell.HostCellForm cell (NO) (NpO) R' X (EJ) (by kernel_exact B.Cw)

/-- A statement about a proof of `NeZero n` holds at every other proof of it. -/
theorem neZero_transport {n : ℕ} (Φ : NeZero n → Prop) (i j : NeZero n) (h : Φ i) : Φ j := h

set_option maxHeartbeats 250000

/-- **The cell premises at every placement from those at the cell's own codes** (Lemma 15.17): every placement of the
codes of the verification component at a cell is that of the cell's own codes, and the readers of the fused letters
are the refined readers of head cuts of the readers of the action of the comparison codes (`RNatCell.OwnReadersAt`).
-/
theorem rnatBentCells_of_own (h : RNatBentCellsOwn) : RNatBentCells := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨Lc, L, J, e, hLc, hNp, hJ, hD⟩ := hown
  subst e
  cases hNp
  obtain ⟨hmem, H, HL, LR, hHA, hcnt, hHZ, hHZc, rfl⟩ := (cell.readersAtOpened_rfl J R' X E).mp hJ
  exact h C hs finite roots pair S cell Lc L J
    (neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc)
    hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE
    (neZero_transport (fun i => @RNatCell.OwnDiagIn q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc _ _ _ _ Cd X.L) _ _
      hD) hav hsupp

set_option maxHeartbeats 800000 in
/-- **The cell premises with the member laws at every placement from those at the cell's own codes** (Lemma 15.17): as
`rnatBentCells_of_own`. -/
theorem rnatBentCellsMem_of_own (h : RNatBentCellsOwnMem) : RNatBentCellsMem := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨Lc, L, J, e, hLc, hNp, hJ, hD⟩ := hown
  subst e
  cases hNp
  obtain ⟨hmem, H, HL, LR, hHA, hcnt, hHZ, hHZc, rfl⟩ := (cell.readersAtOpened_rfl J R' X E).mp hJ
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw⟩ := h C hs finite roots pair S cell Lc L J
    (neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc)
    hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE
    (neZero_transport (fun i => @RNatCell.OwnDiagIn q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc _ _ _ _ Cd X.L) _ _
      hD) hav hsupp
  exact ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, by kernel_exact hcw⟩

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record
