module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortBridgeTest
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSortsD
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bridge and the merged reading of the codes of the cell through a word (Lemma 15.17)

Lemma 15.17, at the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), for an arbitrary
word `A` over the alphabet of the cell in place of the letter of a vacuum lift.

* `RNatCell.sortsHostA`: the transport of the host cable `strandSortG1` of a code through `A`;
* `RNatCell.sortsPinA`: the adjoint reading of `strandSortG1` at the pins;
* `RNatCell.sortsD_bridgeA`: **after the inclusion of the code, its passage through `A` is the adjoint of the
  reading of `strandSortG1` after `A` passing the pins**;
* `RNatCell.sortsD_mergeReadA`: **the step merge at the pair of the cell carries the reading at the pins to the
  transport of the host cable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.TUPY

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (A : Detectors.Alpha.AWords (LObjY))

open scoped Notation.NYD Notation.WuS

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ID[" t "]" => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word

set_option hygiene false in
local notation "QA[" t "]" => (show Matrix (XA × ID[t]) (ID[t] × XA) ℂ from
  Y.sortsOwnPassD hper sc kc Dd L A t)

set_option hygiene false in
local notation "EmD[" t "]" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

set_option hygiene false in
local notation "eD[" t "]" => Y.sortsCoordsD hper sc kc Dd t

/-- **The transport of the host cable of a code at the sorts through a word `A`** (Lemma 15.17): the reading at the
pair of `strandSortG1`, on the coordinates of the code word beside `A`. -/
abbrev sortsHostA (t : RNatSort) : Matrix (Fin Y.O.k × (XA × WuS[t])) (Fin Y.O.k × (WuS[t] × XA)) ℂ :=
  (((CTY) (Y.strandSortG1 A (sc t)))ᴴ.submatrix
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
      (congrArg (ExtCY).wordObj (Y.strandRword_sortL A (sc t))))).symm.trans
        (cellAppendEquiv Y (sc t).U A)).symm))
    ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
      (congrArg (ExtCY).wordObj (Y.strandRword_sortR A (sc t))))).symm.trans
        (cellAppendEquiv Y A (sc t).U)).symm))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm

/-- **The adjoint reading at the pins of the host cable of a code at the sorts through a word `A`.** -/
abbrev sortsPinA (t : RNatSort) : Matrix ((TUPY × WuS[t]) × XA) (TUPY × (XA × WuS[t])) ℂ :=
  Y.strandSortPinG A (sc t)

/-- **The bridge of a code with the comparison codes on their sub-codes through a word `A` with the pin cable of its
host cable** (Lemma 15.17): after the inclusion of the code, its passage through `A` is the adjoint of the reading
of `strandSortG1` after `A` passing the pins; at a comparison sort the inclusion is the inclusion of the code after
the isometry of the sub-code. -/
theorem sortsD_bridgeA (t : RNatSort) :
    QA[t] * (EmD[t] ⊗ₖ (1 : Matrix (XA) (XA) ℂ)) =
      ((sortsPinA Y sc A t * ((S.outer.framePassage (Fine.wordCar (PcY) ((CBaseY) A)) (Fine.lastTwo Y.O.sort))ᴴ ⊗ₖ
        (1 : Matrix (WuS[t]) (WuS[t]) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
        ((Equiv.refl _).prodCongr ((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
        (((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)) *
        (EmD[t] ⊗ₖ (1 : Matrix (XA) (XA) ℂ)) := by
  cases t with
  | grade =>
    have e : Y.sortsOwnPassD hper sc kc Dd L A .grade = Y.strandSortOwnPass A (sc .grade) :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword A)).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword A) .grade)
    rw [e]
    exact bridge_of_cableBridge _ _ _ _ (sc .grade).K.embR_iso (Y.strandSort_cableBridge A (sc .grade) hper)
  | centre =>
    have e : Y.sortsOwnPassD hper sc kc Dd L A .centre = Y.strandSortOwnPass A (sc .centre) :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword A)).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword A) .centre)
    rw [e]
    exact bridge_of_cableBridge _ _ _ _ (sc .centre).K.embR_iso (Y.strandSort_cableBridge A (sc .centre) hper)
  | comp j =>
    have e : Y.sortsOwnPassD hper sc kc Dd L A (.comp j) = Y.strandSortOwnPass A (sc (.comp j)) :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword A)).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword A) (.comp j))
    rw [e]
    exact bridge_mul_right _ _ _ (Dd j).v
      (bridge_of_cableBridge _ _ _ _ (sc (.comp j)).K.embR_iso (Y.strandSort_cableBridge A (sc (.comp j)) hper))

/-- **The step merge at the pair of the cell carries the reading at the pins of the host cable of a code at the
sorts through a word `A` to the transport of the host cable** (Lemma 15.17). -/
theorem sortsD_mergeReadA (t : RNatSort) :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (sortsPinA Y sc A t)ᴴ.submatrix
          (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
          (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      sortsHostA Y sc A t * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ)) :=
  Y.strandSort_mergeReadG A (sc t)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
