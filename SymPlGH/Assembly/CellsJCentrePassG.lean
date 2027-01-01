module

public import SymPlGH.Assembly.CellsJCentreMarginalPlain
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Assembly.Notation

/-!
# The block weights of the joint selectors of the plain marginal pass the pair passage of each fused letter
(Lemma 15.17)

At every cell and both fused letters `a`, the block weights of the joint selector of the comparison code of `a` pass
the pair passage of `a` (`cellsJCentrePassG_of`, at the plain marginal `cells_j_centre_pass_g`): the pair-carrier squares
of the push-forward hold at every pair (`openedNewCodes_pair_natural`), so no transport between the shores is needed.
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

/-- **The block weights of the joint selectors of the plain marginal pass the pair passage of each fused letter at every
cell**: `c_a (G ⊗ 1) = (1 ⊗ G) c_a` at the pair `a` of the comparison code, for the weights
`cellsJCentreSelectorGOfMarginal F`: the input `hpassG` of the right met traces. -/
theorem cellsJCentrePassG_of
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
        X.pairPassB a * ((∑ β, (cellsJCentreSelectorGOfMarginal @F) C hs finite roots pair S cell L R' X J hmem
            hright a i c x β • X.blockE β) ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) =
        ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
          ∑ β, (cellsJCentreSelectorGOfMarginal @F) C hs finite roots pair S cell L R' X J hmem hright a i c x β •
            X.blockE β) * X.pairPassB a := by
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
    a c.1 c.2 i x
    _ hG2

/-- **The block weights of the joint selectors of the plain marginal pass the pair passage of each fused letter at
every cell**: the input `hpassG` of `cellsJRightMet_of_jointWeights` at `cellsJCentreMarginalF`. -/
theorem cells_j_centre_pass_g :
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
        X.pairPassB a * ((∑ β, (cellsJCentreSelectorGOfMarginal @cellsJCentreMarginalF) C hs finite roots pair S cell
            L R' X J hmem hright a i c x β • X.blockE β) ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) =
        ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
          ∑ β, (cellsJCentreSelectorGOfMarginal @cellsJCentreMarginalF) C hs finite roots pair S cell L R' X J hmem
            hright a i c x β •
            X.blockE β) * X.pairPassB a :=
  cellsJCentrePassG_of (fun C hs finite roots pair _ _ S cell L a =>
    star (cellsJCentreMarginalScale C hs finite roots pair S cell L a)) @cellsJCentreMarginalF_word

end SymPlGH.Assembly.OuterJoin
