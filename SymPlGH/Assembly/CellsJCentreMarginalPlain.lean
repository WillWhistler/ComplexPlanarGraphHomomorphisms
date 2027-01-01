module

public import SymPlGH.Assembly.CellsJCentreSelectorCentral
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Assembly.Notation

/-!
# The plain first marginal of the centre at every cell and its selector leaves (Lemma 15.17)

Lemma 15.17 (A).

The controlled first marginal of the centre at every cell is the plain one: the normalized first position map on the cut
range, `λ f` with `λ = b_J / b_Z`, read on the sub-code of the whole bundle and constant in the old junction
(`cellsJCentreMarginalF`, `F((b, p), z) = λ conj(M(z, b))` for the push-forward `M = cellJZCutPushD`). Its map of the
ordered word is the marked map of the push-forward with the scale `conj λ` (`cellsJCentreMarginalF_word`), so the joint
selectors are central (`cells_j_centre_selector_fam_central`) and their block weights pass the pair passage of the left
shore (`cells_j_centre_pass_g0`).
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

/-- **The scale of the normalized first marginal** (Lemma 15.17): `λ = b_J / b_Z`, so that the
normalized position map carries the unit of the centre to the unit of the comparison code. -/
def cellsJCentreMarginalScale :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2), ℂ :=
  fun C hs finite roots pair _ _ S cell L a =>
    (RNatCell.jCutWordCode cell (JDc).Dm (JDc).n (JDc).h (JDc).hs).b / (RNatCell.zWordCode cell).b

/-- **The plain controlled first marginal of the centre at every cell** (Lemma 15.17):
`F((b, p), z) = λ conj(M(z, b))`, the normalized first position map on the cut range read on the sub-code of the whole
bundle, constant in the old junction. -/
def cellsJCentreMarginalF :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ :=
  fun C hs finite roots pair _ _ S cell L a y z =>
    cellsJCentreMarginalScale C hs finite roots pair S cell L a *
      star ((kcast% (MDc a) : Matrix ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H ℂ) z y.1)

/-- The conjugate of a scaled conjugate reading is the reading scaled by the conjugate scale. -/
theorem cellsJ_star_scaled_reading {Z J O : Type*} (c : ℂ) (M : Matrix Z J ℂ) :
    (Matrix.of fun z (y : J × O) => star (c * star (M z y.1)) : Matrix Z (J × O) ℂ) =
      Matrix.of fun z y => star c * M z y.1 := by
  ext z y
  simp only [Matrix.of_apply, star_mul', star_star]

/-- **The map of the ordered word of the plain marginal is the marked map of the push-forward** with the scale
`conj λ`. -/
theorem cellsJCentreMarginalF_word :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        marginalWordMap (Dt := DtD) (L := L) a (cellsJCentreMarginalF C hs finite roots pair S cell L a) =
          JointSelector.markedMap (Dt := DtD) L a (M₀ := kcast% (MDc a))
            (star (cellsJCentreMarginalScale C hs finite roots pair S cell L a)) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L a
  kernel_exact cellsJ_star_scaled_reading
    (O := ((openedNewCodes DtD L).family.code (Sum.inl true)).H ×
      ((openedNewCodes DtD L).family.code (Sum.inl false)).H)
    (cellsJCentreMarginalScale C hs finite roots pair S cell L a)
    (kcast% (MDc a) : Matrix ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H
      ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H ℂ)

/-- **The joint selectors of the plain marginal are central at every cell**: the input `hc` of
`cellsJCentreSelectorRead_ofMarginal` at `cellsJCentreMarginalF`. -/
theorem cells_j_centre_selector_fam_central :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))),
        leftMulM R'.toSlotFrame.mul
            (centreJointSelector R' a (cellsJCentreMarginalF C hs finite roots pair S cell L a) i c x) =
          rightMulM R'.toSlotFrame.mul
            (centreJointSelector R' a (cellsJCentreMarginalF C hs finite roots pair S cell L a) i c x) :=
  cellsJCentreSelectorFamCentral_of (fun C hs finite roots pair _ _ S cell L a =>
    star (cellsJCentreMarginalScale C hs finite roots pair S cell L a)) @cellsJCentreMarginalF_word

/-- **The block weights of the joint selectors of the plain marginal pass the pair passage of the left shore at every
cell**: the third conjunct of `RNatCell.LegsCentreSelector` at `cellsJCentreMarginalF`. -/
theorem cells_j_centre_pass_g0 :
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
        X.pairPassB 0 * ((∑ β, (cellsJCentreSelectorGOfMarginal @cellsJCentreMarginalF) C hs finite roots pair S cell
            L R' X J hmem hright a i c x β • X.blockE β) ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
        ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ
          ∑ β, (cellsJCentreSelectorGOfMarginal @cellsJCentreMarginalF) C hs finite roots pair S cell L R' X J hmem
            hright a i c x β •
            X.blockE β) * X.pairPassB 0 :=
  cellsJCentrePassG0_of (fun C hs finite roots pair _ _ S cell L a =>
    star (cellsJCentreMarginalScale C hs finite roots pair S cell L a)) @cellsJCentreMarginalF_word

end SymPlGH.Assembly.OuterJoin
