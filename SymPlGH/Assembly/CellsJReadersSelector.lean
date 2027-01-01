module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Assembly.CellsJBinderOf
public import SymPlGH.Evaluation.Odd.Record.LegsSecondComparisonWhole
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Assembly.Notation

/-!
# The centre selects on the readers of the scaled legs at every cell (Lemma 15.17)

Lemma 15.17 (A), Lemma 13.19.

The premise `hsel` of `statements_of_open` (`RNatCell.JScaledSelectorAt` at the sub-codes of the cut range, the legs
words and the scale of the cut) from three facts at the readers of the scaled legs, for block weights `G_β` of the
selector at each fused letter, reader, pair of old slots and slot of the centre (`cellsJReadersSelector_of`):

* the place cut of the host action of the centre on the old three-place product is `(G ⊗ 1)` times it
  (`hselL`);
* the place cut commutes with the old three-place product (`hcommZ`);
* `G = Σ_β G_β E_β` passes the pair passage of the left shore, `c (G ⊗ 1) = (1 ⊗ G) c` (`hpassG`);

the second-leg comparison of the scaled legs holds at the whole diagonal instance
(`RNatCell.legsSecondComparison_whole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open ResolvedChargedData
open scoped Kronecker

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc Notation.EX SymPlGH.Notation.HA

set_option hygiene false in
local notation "ZA" j:max => ResolvedChargedData.centreHostAction DtD L
  (cellsJCentreAct C hs finite roots pair S cell L) j

set_option hygiene false in
local notation "D3" a:max i:max c:max =>
  ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
    X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i)

set_option hygiene false in
local notation "GsS" a:max i:max c:max x:max =>
  (∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a i c x β • X.blockE β)

/-- **The centre selects on the readers of the scaled legs at every cell** (Lemma 15.17
(A)): the premise `hsel` of `statements_of_open`, from the selector of the centre on the old three-place products
(`hselL`, the block weights `Gs` of the selector), the commutation of the place cut of the centre with them
(`hcommZ`) and the passage of the pair passage of the left shore by the block sums (`hpassG`). -/
theorem cellsJReadersSelector_of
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
    (hselL : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x * D3 a i c =
              (GsS a i c x ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
                D3 a i c)
    (hcommZ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x * D3 a i c =
              D3 a i c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x)
    (hpassG : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            X.pairPassB 0 * (GsS a i c x ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
              ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ
                GsS a i c x) * X.pairPassB 0) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
          cell.JScaledSelectorAt _ L HWc ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) := by
  intro q P Rp D s C hs finite roots pair inR inL S cell L
  refine ⟨?_, ?_⟩
  · intro Cd k R' hwZ X J hmem hright hJ κ hκ
    subst hκ
    exact kex% (app_unchecked% (@Gs) q P Rp D s C hs finite roots pair inR inL S cell L Cd k R' X J hmem hright)
      (app_unchecked% (@hselL) q P Rp D s C hs finite roots pair inR inL S cell L Cd k R' X J hmem hright hJ)
      (app_unchecked% (@hcommZ) q P Rp D s C hs finite roots pair inR inL S cell L Cd k R' X J hmem hright hJ)
      (app_unchecked% (@hpassG) q P Rp D s C hs finite roots pair inR inL S cell L Cd k R' X J hmem hright hJ)
  · kernel_exact app_unchecked% (@RNatCell.legsSecondComparison_whole) q P Rp D (2 ^ s)
      (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (two_lt_two_pow hs) L HWc

end SymPlGH.Assembly.OuterJoin
