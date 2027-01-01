module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreRangeCommCell
public import SymPlGH.Assembly.Notation

/-!
# The centre cut commutes with the old three-reader pieces at every cell, from the controlled first marginal
Lemma 15.17

Section 15 (the first position map kept by the comparison code), Lemma 15.17, Section 15 (A) (the old
junction `p_a B^R_v B^L_u`).

At every cell, for an action `A` of the coordinates of the opened word of the centre, natural for the pair passages
(`hActZ`), acting by places (`hρZ`) and whose host action has the controlled first marginal (1A) against the scaled
legs of the chart of the host letters and the head pin blocks (`hmarg`), the place cuts of the centre commute with the
old three-reader pieces `D^L_(i_L) D^R_(i_R) Θ_i` (`cellsJCentreRangeComm_of_marginal`, by
`RNatCell.centreCut_comm_pieces_of_marginal`): the range form `hrange` of `cellsJLeftMet_of_selector`. No commutation
of the centre cut with the reader `Θ_i` alone and no centrality of the selector of the centre are used.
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
  SymPlGH.Notation.ZA Notation.ActC

set_option hygiene false in
local notation "CutC" a:max c:max => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false)
  (HA false a) c.1 * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2)

set_option hygiene false in
local notation "ZX" a:max x:max => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
  (ZA a) x)

set_option hygiene false in
local notation "ThI" a:max i:max => (X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i)

/-- **The place cuts of the centre commute with the old three-reader pieces at every cell, from the controlled first
marginal** (Lemma 15.17): for an action `A` of the coordinates of the opened word of the centre,
natural for the pair passages (`hActZ`), acting by places (`hρZ`), whose host action has slices
`Σ_y F(y, z) p_(y_J) (Q_(y_p) ⊗ 1)` in the slices of the scaled legs and the head pin blocks (`hmarg`, (1A)), at every
frame resolution, charged datum and readers of the scaled legs, `D^Z_x (D^L D^R Θ_i) = (D^L D^R Θ_i) D^Z_x`. -/
theorem cellsJCentreRangeComm_of_marginal
    (A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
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
            (cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
          ∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
            (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
            ZX a x *
              (CutC a c *
                ThI a i) =
            (CutC a c *
                ThI a i) * ZX a x := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L Cd k R' X J hmem hright hJρ a i c x
  have hflipD : ∀ t o x, passageBlock (oldMix S (DtD t).code (DtD t).word (DtD t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0 := fun t o x =>
    cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 t o x
  have h := cell.centreCut_comm_pieces_of_marginal L cell.M (fun _ _ => rfl) R' X J hmem hright hflipD HWc _ hJρ
    (A C hs finite roots pair S cell L) (hActZ C hs finite roots pair S cell L) (hρZ C hs finite roots pair S cell L)
    (fun j => ⟨F C hs finite roots pair S cell L j, hmarg C hs finite roots pair S cell L j⟩) a x c.1 c.2 i
  exact h

end SymPlGH.Assembly.OuterJoin
