module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelectorJoint
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Assembly.Notation

/-!
# The centre selector on the old three-reader pieces at every cell (Lemma 15.17)

Lemma 15.17, (A), Lemma 13.19.

For a family `g` of frame vectors indexed by a comparison slot, a pair of old places and a place of the centre, the
block weights of `g` (`cellsJCentreSelectorGOf`). When the slices of the host action of the centre are given by a
controlled first marginal `r_z = Σ_(b, p) F((b, p), z) ρ_b (Q_p ⊗ 1)` over the slices `ρ_b` of the scaled legs and the
head pin blocks `Q_p` (`hmarg`), the joint operator `Σ conj(F) R(γ_x(e_z)) B_J(b) B^R(p_R) B^L(p_L)` is the right
multiplication by `g` (`hg`), and `g` is central (`hc`), each place cut of the centre acts on each old three-reader
piece `D^L_(i_L) D^R_(i_R) Θ_i` by the block sum of these weights (`cellsJCentreSelectorRead_of`). For `g` the joint
selector of the ordered word mapped by the marginal (`centreJointSelector`), `hg` holds
(`rightMulM_centreJointSelector`), which leaves the marginal and the centrality of the joint selector
(`cellsJCentreSelectorGOfMarginal`, `cellsJCentreSelectorRead_ofMarginal`).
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
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc Notation.EX SymPlGH.Notation.HA Notation.ActC

/-- **The block weights of the centre selectors at every cell**: for a family `g` of frame vectors indexed by a
comparison slot, a pair of old places and a place of the centre, the weights `G_β` of `R(g) = Σ_β G_β E_β`
(`ResolvedChargedData.blockWeights`). -/
def cellsJCentreSelectorGOf
    (g : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))), Fin k → ℂ) :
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
          ∀ a, Fin ((EX).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
            Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ :=
  fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L {_ _} R' X J hmem hright a i c x =>
    X.blockWeights (g C hs finite roots pair S cell L R' a i c x)

/-- **The place cuts of the centre select block sums on the old three-reader pieces at every cell**
(Lemma 15.17): for a controlled first marginal of the host action of the centre over
the slices of the scaled legs and the head pin blocks (`hmarg`), whose joint operator is the right multiplication by
a central `g` (`hg`, `hc`), at readers acting by the scaled legs
`D^Z_x (D^L_(i_L) D^R_(i_R) Θ_i) = ((Σ_β G_β E_β) ⊗ 1) (D^L_(i_L) D^R_(i_R) Θ_i)` with the weights of
`cellsJCentreSelectorGOf g`. -/
theorem cellsJCentreSelectorRead_of
    {A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ}
    {F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ}
    {g : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))), Fin k → ℂ}
    (hmarg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2) z,
        placeSlice (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) z =
          ∑ y, F C hs finite roots pair S cell L a y z • (placeSlice (openedPointAction DtD L ActC a) y.1 *
            (cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (hg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))),
        ∑ z, ∑ y, star (F C hs finite roots pair S cell L a y z) •
            (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) x z) *
              (CentreSelector.oldMult ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a)))
                  (fun b => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp a)) i b)) y.1 *
                (CentreSelector.oldMult ((openedNewCodes DtD L).family.code (Sum.inl true))
                    (fun h => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 h)) y.2.2 *
                  CentreSelector.oldMult ((openedNewCodes DtD L).family.code (Sum.inl false))
                    (fun h => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 h)) y.2.1))) =
          rightMulM R'.toSlotFrame.mul (g C hs finite roots pair S cell L R' a i c x))
    (hc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))),
        leftMulM R'.toSlotFrame.mul (g C hs finite roots pair S cell L R' a i c x) =
          rightMulM R'.toSlotFrame.mul (g C hs finite roots pair S cell L R' a i c x)) :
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
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
                (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) x *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
              ((∑ β, cellsJCentreSelectorGOf g C hs finite roots pair S cell L R' X J hmem hright a i c x β •
                  X.blockE β) ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' X J hmem hright hJ a i c x
  have hflipD : ∀ t o x, passageBlock (oldMix S (DtD t).code (DtD t).word (DtD t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0 := fun t o x =>
    cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 t o x
  have hr : ∀ z, placeSlice (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) z =
      ∑ y, F C hs finite roots pair S cell L a y z • (X.compSliceR J a y.1 *
        (show Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ from
        cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) := fun z => by
    unfold ResolvedChargedData.compSliceR
    rw_shared hJ
    kernel_exact @hmarg q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L a z
  kernel_exact cell.placeCut_three_cell_blockSum L R' X J hmem hright hflipD (fun _ _ => rfl)
    (cell.splitHeads_cross L R' X hflipD)
    (cell.splitHeads_commL L R' X J hmem hright hflipD HWc _ hJ (fun _ _ => rfl))
    (cell.splitHeads_commR L R' X J hmem hright hflipD HWc _ hJ (fun _ _ => rfl)) a
    (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a)
    (F C hs finite roots pair S cell L a) hr i c x (g C hs finite roots pair S cell L R' a i c x)
    (@hg q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' a i c x)
    (@hc q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L Cd k R' a i c x)

/-- **The block weights of the joint selectors of a controlled first marginal at every cell**
(`cellsJCentreSelectorGOf` at `centreJointSelector`). -/
def cellsJCentreSelectorGOfMarginal
    (F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ) :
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
          ∀ a, Fin ((EX).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
            Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ :=
  cellsJCentreSelectorGOf (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L {_ _} R' a i c x =>
    centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x)

/-- **The place cuts of the centre select block sums on the old three-reader pieces, from the marginal**: `cellsJCentreSelectorRead_of` for the joint selectors of the marginal, whose multiplier
identity holds (`rightMulM_centreJointSelector`); the inputs are the marginal (`hmarg`) and the centrality of the joint
selectors (`hc`). -/
theorem cellsJCentreSelectorRead_ofMarginal
    {A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ}
    {F : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
          ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H → ℂ}
    (hmarg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2) z,
        placeSlice (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) z =
          ∑ y, F C hs finite roots pair S cell L a y z • (placeSlice (openedPointAction DtD L ActC a) y.1 *
            (cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (hc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k) (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
          (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
          (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))),
        leftMulM R'.toSlotFrame.mul (centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x) =
          rightMulM R'.toSlotFrame.mul (centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x)) :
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
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
                (ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) a) x *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
              ((∑ β, (cellsJCentreSelectorGOfMarginal @F) C hs finite roots pair S cell L R' X J hmem hright a i c x
                    β •
                  X.blockE β) ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) := by
  kernel_exact @cellsJCentreSelectorRead_of @A @F
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L {_ _} R' a i c x =>
      centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x) @hmarg
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L {_ _} R' a i c x =>
      rightMulM_centreJointSelector R' a (F C hs finite roots pair S cell L a) i c x) @hc

end SymPlGH.Assembly.OuterJoin
