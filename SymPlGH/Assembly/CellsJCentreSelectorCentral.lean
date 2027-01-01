module

public import SymPlGH.Assembly.CellsJCentreSelector
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Evaluation.Odd.Record.JointSelectorMarked
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesFullDiag
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Assembly.Notation

/-!
# The joint selectors of the plain marginal are central and pass the pair passage at every cell (Lemma 15.17)

Lemma 15.17 (A).

At every cell, for a controlled first marginal whose map of the ordered word is the push-forward of the first position
map on the cut range, read on the sub-code of the whole bundle and constant in the old controls
(`marginalWordMap F = markedMap (cellJZCutPushD …) c`), the joint selectors `centreJointSelector` are central
(`cellsJCentreSelectorFamCentral_of`, the input `hc` of `cellsJCentreSelectorRead_ofMarginal`) and their block weights
pass the pair passage of the left shore (`cellsJCentrePassG0_of`): from the squares of the push-forward
(`cellJZCutPushD_openedV`, `_openedW`, `cellJZCutPushD_hO`) and `JointSelector.markedSelector_central`,
`markedSelector_hpassG`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record (pointReaders)
open ResolvedChargedData
open scoped Kronecker

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.JDc Notation.MDc Notation.EX

/-- **The joint selectors of the plain marginal are central at every cell**: the input `hc` of
`cellsJCentreSelectorRead_ofMarginal`, when the map of the ordered word of the marginal is the push-forward of the
first position map, constant in the old controls. -/
theorem cellsJCentreSelectorFamCentral_of
    {F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ}
    (cF : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2), ℂ)
    (hF : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        marginalWordMap (Dt := DtD) (L := L) a (F C hs finite roots pair S cell L a) =
          JointSelector.markedMap (Dt := DtD) L a (M₀ := kcast% (MDc a)) (cF C hs finite roots pair S cell L a)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))),
        leftMulM R'.toSlotFrame.mul (centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x) =
          rightMulM R'.toSlotFrame.mul (centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' a i c x
  have hV : ∀ m, MatrixPassNatural ((DtD (RNatSort.comp a)).passV m) ((DtD RNatSort.centre).passV m)
      (kcast% (MDc a)) :=
    fun m => by
      kernel_exact RNatCell.cellJZCutPushD_openedV cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) m
  have hW : ∀ m, MatrixPassNatural ((DtD (RNatSort.comp a)).passW m) ((DtD RNatSort.centre).passW m)
      (kcast% (MDc a)) :=
    fun m => by
      kernel_exact RNatCell.cellJZCutPushD_openedW cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) m
  have hO : ∀ o, MatrixPassNatural (oldMix S (DtD (RNatSort.comp a)).code (DtD (RNatSort.comp a)).word
      (DtD (RNatSort.comp a)).emb o)ᴴ (oldMix S (DtD RNatSort.centre).code (DtD RNatSort.centre).word
      (DtD RNatSort.centre).emb o)ᴴ (kcast% (MDc a)) :=
    fun o => by
      kernel_exact RNatCell.cellJZCutPushD_hO cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) o
  have hD := cellCodes_P_oneD cell (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1
  have e := JointSelector.markedSelector_central L R' a hV hW hO (cF C hs finite roots pair S cell L a) hD c.1 c.2 i x
  unfold centreJointSelector
  rw_shared @hF q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L a
  kernel_exact e

/-- **The block weights of the joint selectors of the plain marginal pass the pair passage of the left shore at every
cell**: `c₀ (G ⊗ 1) = (1 ⊗ G) c₀` for the weights `cellsJCentreSelectorGOfMarginal F`, the third
conjunct of `RNatCell.LegsCentreSelector`. -/
theorem cellsJCentrePassG0_of
    {F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ}
    (cF : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2), ℂ)
    (hF : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        marginalWordMap (Dt := DtD) (L := L) a (F C hs finite roots pair S cell L a) =
          JointSelector.markedMap (Dt := DtD) L a (M₀ := kcast% (MDc a)) (cF C hs finite roots pair S cell L a)) :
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
            X.imgJ (X.actJ J))
          (a : Fin 2) (i : Fin ((EX).rs a).n)
          (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
          (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
        X.pairPassB 0 * ((∑ β, (cellsJCentreSelectorGOfMarginal @F) C hs finite roots pair S cell L R' X J hmem
            hright a i c x β • X.blockE β) ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
        ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ
          ∑ β, (cellsJCentreSelectorGOfMarginal @F) C hs finite roots pair S cell L R' X J hmem hright a i c x β •
            X.blockE β) * X.pairPassB 0 := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' X J hmem hright a i c x
  have hV : ∀ m, MatrixPassNatural ((DtD (RNatSort.comp a)).passV m) ((DtD RNatSort.centre).passV m)
      (kcast% (MDc a)) :=
    fun m => by
      kernel_exact RNatCell.cellJZCutPushD_openedV cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) m
  have hW : ∀ m, MatrixPassNatural ((DtD (RNatSort.comp a)).passW m) ((DtD RNatSort.centre).passW m)
      (kcast% (MDc a)) :=
    fun m => by
      kernel_exact RNatCell.cellJZCutPushD_openedW cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) m
  have hO : ∀ o, MatrixPassNatural (oldMix S (DtD (RNatSort.comp a)).code (DtD (RNatSort.comp a)).word
      (DtD (RNatSort.comp a)).emb o)ᴴ (oldMix S (DtD RNatSort.centre).code (DtD RNatSort.centre).word
      (DtD RNatSort.centre).emb o)ᴴ (kcast% (MDc a)) :=
    fun o => by
      kernel_exact RNatCell.cellJZCutPushD_hO cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
        (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
        (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)) (two_lt_two_pow hs) cell.centreLetterDataOld
        (kcast% ((SCc (RNatSort.comp a)).Hd)) o
  have hD := cellCodes_P_oneD cell (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1
  have hc := cellsJCentreSelectorFamCentral_of @cF @hF C hs finite roots pair S cell L R' a i c x
  have hG := X.blockWeights_spec _ hc
  have eg : centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x =
      JointSelector.jointSelector R' (Sum.inl false) (Sum.inl true) (Sum.inr (RNatSort.comp a))
        (Sum.inr RNatSort.centre)
        (JointSelector.markedMap (Dt := DtD) L a (M₀ := kcast% (MDc a)) (cF C hs finite roots pair S cell L a))
          c.1 c.2 i x := by
    unfold centreJointSelector
    rw_shared @hF q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L a
    kernel_refl
  have hG2 := (congrArg (rightMulM R'.toSlotFrame.mul) eg).symm.trans hG
  kernel_exact JointSelector.markedSelector_hpassG L R' a hV hW hO (cF C hs finite roots pair S cell L a) hD
    0 c.1 c.2 i x
    _ hG2

end SymPlGH.Assembly.OuterJoin
