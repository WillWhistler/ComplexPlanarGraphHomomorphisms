module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Assembly.CellsJHeadWeights
public import SymPlGH.Evaluation.Odd.Record.CompositeCountsSelectorL
public import SymPlGH.Assembly.Notation

/-!
# The frame counts of the head pieces at every cell through the centre selector (Lemma 15.17)

Lemma 15.17 and Sections 13 and 15.

The frame premise `hcnt` of `statements_of_open`, as `cellsJFrameCounts_of_centre`, with the left counts of the
composite pieces transferred from the old three-reader pieces through the selector of the centre: each place cut of the
centre acts on each old three-reader piece through a combination of block units of the reference (`hsel`,
Lemma 15.17), the old pieces
have their coarse traces on the left from the idempotent left head columns (`hWL`), and the refined pieces agree with
them at every block they meet. The right traces of the refined pieces at the blocks they meet (`hR`) are read at the
surviving transported centre index of each copy (Section 15 , Section 15), not through the whole
pair bundle (`RNatCell.composite_countsAt_heads_centreHost_selectorL`). No characters, points or cuts of the centre,
no row forms of the centre and no carried masks of cancelled weights are used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.EX SymPlGH.Notation.HA
  SymPlGH.Notation.ZA SymPlGH.Notation.PWc SymPlGH.Notation.KJ Notation.WLC_DhN_etc Notation.ActC Notation.QJ_2
  SymPlGH.Notation.HLn_HRn Notation.HZn Notation.HJn Notation.PassFN SymPlGH.Notation.PassN

set_option maxHeartbeats 1600000 in
/-- **The frame counts of the head pieces at every cell through the centre selector** (Lemma 15.17):
the conclusion of `cellsJFrameCounts_of_centre`, for an action `A` of the
coordinates of the opened word of the centre natural for the passages (`hActZ`), acting by places (`hρZ`), with actual
adjoint coaction (`hA`), with the controlled first marginal (1A) against the scaled legs and the head pin blocks
(`F`, `hmarg`, so that its place cuts commute with the old pieces, `RNatCell.centreCut_comm_pieces_of_marginal`) and
with algebraic slices (`hAalg`); the left head weights idempotent (`hWL`) with the joint slice traces (`hjS`); the
slices of the comparison codes natural for the pair passages (`hnatJ`); the place cuts of the centre selecting from
each old piece a combination of block units (`Gs`, `hsel`); and the right traces of the refined pieces at the blocks
they meet (`hR`). -/
theorem cellsJFrameCounts_of_selector
    (A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hAturn : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), A C hs finite roots pair S cell L = cellsJCentreAct C hs finite roots pair S cell L)
    (hActZ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t, PassReaderNatural
            ((pairFirstCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j).pass t)
            ((openedCodeOpening DtD L RNatSort.centre).cable t) (A C hs finite roots pair S cell L j))
    (hρZ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j,
            ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ZA j))
    (hA : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j,
        (fun (wy : openedIdx S (DtD RNatSort.centre).word × Fin q) y =>
          (A C hs finite roots pair S cell L j wy.1)ᴴ wy.2 y) ∈
        (Lp).currentCodeMapBank
        (shores (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (Fin.append (shores (openedKeptWord D (2 ^ s) (DtD RNatSort.centre).word))
          (shores (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1)))))))
        (currents (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (Fin.append (currents (openedKeptWord D (2 ^ s) (DtD RNatSort.centre).word))
          (currents (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1)))))))
        (wordPinChart (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (orderedProductChart (openedKeptChart S (DtD RNatSort.centre).word)
          (wordPinChart (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))))
    (F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (hmarg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2) z,
        placeSlice (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) z =
          ∑ y, F C hs finite roots pair S cell L a y z • (placeSlice (openedPointAction DtD L ActC a) y.1 *
            (cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (hAalg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j h u v, IsAlgebraic ℚ (placeSlice (ZA j) h u v))
    (WL : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2), HLn × HRn × HJn j → ℂ)
    (hc_l : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl false)).IsCopy)
    (hcR : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl true)).IsCopy)
    (hWL : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) a pL pR j, ∑ h, ∑ h₂, (KJ a).m j (h, h₂) * WLC a (pL, pR, h) * WLC a (pL, pR, h₂) =
      WLC a (pL, pR, j))
    (hjS : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2) (pL : HLn) (pR : HRn) (h : HJn j),
      (QJ j h * placeSlice (HA true j) pR * placeSlice (HA false j) pL).trace =
        (cell.countScale : ℂ) * star (WLC j (pL, pR, h)))
    (hnatJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t,
      PassReaderNatural (PassN j t) ((openedNewCodes DtD L).family.T t (Sum.inr (RNatSort.comp j)))
        (placeSlice (openedPointAction DtD L ActC j)))
    (Gs : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (openedNewCodes DtD L).charged)
            (openedNewCodes DtD L).letterSort
            (pointReaders R'.toSlotFrame ((openedNewCodes DtD L).points R') ((openedNewCodes DtD L).readers R')))
          (J : OpenedCompReaders DtD L R')
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
            X.imgJ (X.actJ J)),
          ∀ a, Fin ((EX).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
            Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ)
    (hsel : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (openedNewCodes DtD L).charged)
            (openedNewCodes DtD L).letterSort
            (pointReaders R'.toSlotFrame ((openedNewCodes DtD L).points R') ((openedNewCodes DtD L).readers R')))
          (J : OpenedCompReaders DtD L R')
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
            X.imgJ (X.actJ J)),
          J.ρ = openedPointAction DtD L (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
            cell.cellLegsAct DtD cell.jHostChartW HWc j x) →
          (∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
            (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
              ((∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a i c x β • X.blockE β) ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i)))
    (hR : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (openedNewCodes DtD L).charged)
            (openedNewCodes DtD L).letterSort
            (pointReaders R'.toSlotFrame ((openedNewCodes DtD L).points R') ((openedNewCodes DtD L).readers R')))
          (J : OpenedCompReaders DtD L R')
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
            X.imgJ (X.actJ J)),
          J.ρ = openedPointAction DtD L (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
            cell.cellLegsAct DtD cell.jHostChartW HWc j x) →
          ∀ a (p : Fin ((EX).rs a).n × ((Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) ×
            Fin (X.base.slots (Sum.inr RNatSort.centre)))) α,
          ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
              X.blockE α) * (X.pairPassB a *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) * (X.pairPassB a)ᴴ) ≠ 0 →
            (((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
              X.blockE α) * (X.pairPassB a *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) * (X.pairPassB a)ᴴ)).trace =
              (cell.hostDB : ℂ) * (X.blockE α).trace) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ Zc : ∀ (Cd : (openedNewCodes DtD L).family.Coords) {k : ℕ}, Cd.FrameResolution k → Finset ℂ,
          (∀ (Cd : (openedNewCodes DtD L).family.Coords) {k : ℕ} (R' : Cd.FrameResolution k),
            (∀ t i, IsAlgebraic ℚ (R'.ι t i)) → ∀ z ∈ Zc Cd R', IsAlgebraic ℚ z) ∧
          ∀ {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (openedNewCodes DtD L).charged)
            (openedNewCodes DtD L).letterSort
            (pointReaders R'.toSlotFrame ((openedNewCodes DtD L).points R') ((openedNewCodes DtD L).readers R')))
          (J : OpenedCompReaders DtD L R')
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
            X.imgJ (X.actJ J))
          (_hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := DtD) (L := L) R' (copiedPt S),
            z ∈ X.L.complexEmbedding.range)
          (_hfieldZ : ∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range)
          (_hCI : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
            (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws),
          J.ρ = openedPointAction DtD L (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
            cell.cellLegsAct DtD cell.jHostChartW HWc j x) →
          ∃ (H : (EX).HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
            ((EX).headPieces H).CountsAt
              (cell.countScale : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).L.K) ∧
            cell.HeadsAtOpened rfl R' X (EX) H HL LR ∧ cell.CentreCutsTurned L H ∧
              cell.CentreCutsTurnedComm L H := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L
  refine ⟨fun Cd {k} R' => ResolvedChargedData.placeCutEntriesAt (Dt := DtD) (L := L) R' (Sum.inr RNatSort.centre)
    (fun j => ZA j), fun Cd {k} R' hι => kcast% (ResolvedChargedData.placeCutEntriesAt_algebraic (Dt := DtD)
      (L := L) R' (Sum.inr RNatSort.centre) (fun j => ZA j) hι
      (@hAalg q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)),
    ?_⟩
  intro Cd k R' X J hmem hright hfield hfieldZ hCI hJρ
  have hsw : ∀ a, frameSwap (X.pairPass a) * (frameSwap (X.pairPass a))ᴴ = 1 := fun a =>
    cellPairPass_frameSwap_unitary finite R' X a
  have hd0 : (cell.countScale : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (RNatCell.countScale_pos cell).ne'
  have hflipD : ∀ t o x, passageBlock (oldMix S (DtD t).code (DtD t).word (DtD t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0 := fun t o x =>
    cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 t o x
  have hmargc : ∀ j, cell.CentreControlledMarginal DtD L (@A q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
      ActC j := fun j =>
    ⟨@F q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j,
      @hmarg q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j⟩
  have hpassX : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' a) := fun a =>
    ResolvedChargedData.pairPass_carrier (V := (openedNewCodes DtD L).V') (W := (openedNewCodes DtD L).W') X a
  have hu : ∀ a, (X.pairPass a)ᴴ * X.pairPass a = 1 := fun a => cellsJ_pairPass_unitary R' X a
  have hnatJf : ∀ j t, PassReaderNatural (PassN j t)
      ((openedNewCodes DtD L).family.T t (Sum.inr (RNatSort.comp j))) (placeSlice (J.ρ j)) := fun j t => by
    rw_shared hJρ; kernel_exact @hnatJ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j t
  have hjSJ : ∀ j pL pR h, (placeSlice (J.ρ j) h * placeSlice (HA true j) pR * placeSlice (HA false j) pL).trace =
      (cell.countScale : ℂ) * star (WLC j (pL, pR, h)) := fun j pL pR h => by
    rw_shared hJρ; kernel_exact @hjS q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j pL pR h
  have hcLs := fun (a : Fin 2) (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
      (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
      (w : Fin k → ℂ) =>
    openedSuppW₃_comm_rightMulM R' _ _ _ (X.pairPass a) (hu a) (hsw a) (WLC a) iL iR i
      (cell.splitHeads_rightL L R' X hflipD a iL) (cell.splitHeads_rightR L R' X hflipD a iR) (hright a i)
      (cell.countScale : ℂ) (by simp) hd0 (fun pL pR h => hjSJ a pL pR h) w
  have hcoarseL := cell.cellHeadPiece_coarseL_idem L R' X J hmem hright hflipD hfield HWc _ hJρ
    cell.jHostChartW_actual cell.realize_jHostChartW_lact cell.jRealWord_pair_wire
    (cell.cellLegL_actual cell.jHostChartW_actual) (cell.cellLegL_cut cell.jHostChartW)
    (cell.cellLegR_actual cell.jHostChartW_actual) (fun _ _ => rfl) (cell.countScale : ℂ) (by simp)
    WLC (@hc_l q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L) (@hcR q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
    (fun iL iR p q => (openedNewCodes DtD L).headCross_rightMulM R' iL iR p q)
    (@hWL q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L) hcLs hjSJ
  have hselL := @hsel q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' X J hmem hright hJρ
  have h := cell.composite_countsAt_heads_centreHost_selectorL L R' X J hmem hright hflipD hfield HWc _ hJρ
    (fun _ _ => rfl) (@A q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
      (@hActZ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
    (@hρZ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
      hmargc (@hA q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
    (fun j x p q => ResolvedChargedData.placeCut_mem_range_of_at R' (Sum.inr RNatSort.centre) (fun j => ZA j) X
      hfieldZ j x p q) hCI (@Gs q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' X J hmem hright) hselL
    (fun a p α hne => hcoarseL a p α hne)
      (@hR q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' X J hmem hright hJρ)
  cases h with
  | intro H h =>
  cases h with
  | intro HL h =>
  cases h with
  | intro LR h =>
  cases h with
  | intro h1 h =>
  cases h with
  | intro h2 h3 =>
  have eqA : ∀ hw, RNatCell.centreHeadAct (Y := cell) (Dt := DtD) hw (RNatCell.centreKappa cell)
      (RNatCell.zWordCode cell).eOf = A C hs finite roots pair S cell L := fun hw => by
    kernel_exact (@hAturn q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L).symm
  refine kex% H HL LR h1 h2 (fun hw => ?_) (fun hw j x iL iR i => ?_)
  · rw_shared eqA hw
    kernel_exact h3
  · have hc := cell.centreCut_comm_pieces_of_marginal L cell.M (fun _ _ => rfl) R' X J hmem hright hflipD HWc _ hJρ
      (@A q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
        (@hActZ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
          (@hρZ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
      hmargc j x iL iR i
    rw_shared eqA hw
    kernel_exact hc

end SymPlGH.Assembly.OuterJoin
