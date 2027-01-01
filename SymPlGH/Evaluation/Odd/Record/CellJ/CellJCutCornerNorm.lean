module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCornerPoint
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutBridge
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftFlat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadRanks
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The standard norm at the corners of the code on the cut range from its flat trace (Lemma 15.17)

Lemma 15.17 (equal closures of the cup), Section 15.

At the cell of a support pair, for an end-cut map `Dm` with the laws of the code on the cut range (`JCutCodeLaws`), on
the word of the two total-zero lifts (`jLiftCutPull`, `jLiftCutAlg`):

* `jLiftCutGram`, `jLiftCut_unit_gram`: **the unit of the cut code on the lift word has a scalar Gram**, the square of
  the modulus of its scale times the Grams of the states of the two lifts (`LiftPairLaws.unit_gram`);
* `jLiftCutFlatStandard_of_trace`: the flat unit is standard once the flat trace of the projection is that of `u^* u`;
* `jLiftCutCupClosures_of_flatStandard`, `jBtcCut_cupClosures`: a standard flat unit gives equal closures of the cup
  at every natural map, in the ambient and on the algebra of the self-adjoint ranges of `Tc`;
* `jCutCornerUnitNorm_of_flatStandard`, `jCutCornerUnitNorm_of_trace`: **the standard norm at every simple-unit
  corner** (`JCutCornerUnitNorm`), restricting the closures to the corner (`cornerAlgebra_closure`) and reading the
  norm in every unitary super fibre (`unitNorm_of_closure`), from the equality of the flat traces of the projection
  and of `u^* u` alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.CoY Notation.JCRY Notation.etaY Notation.InclActY
  Notation.HY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- **The Gram of the unit of the code on the cut range on the lift word.** -/
def jLiftCutGram : ℂ :=
  (Y.jLiftCutLaws Dm n h).b * starRingEnd ℂ (Y.jLiftCutLaws Dm n h).b *
    ((((UReal) true).κ * starRingEnd ℂ ((UReal) true).κ * ((UReal) true).n) ^ ((PLiftY) true).n *
      (((UReal) false).κ * starRingEnd ℂ ((UReal) false).κ * ((UReal) false).n) ^ ((PLiftY) false).n)

/-- **The unit of the code on the cut range on the lift word has a scalar Gram** (Lemma 15.17): the two lift states
have scalar Grams, and the unit is their tensor times the scale of the laws. -/
theorem jLiftCut_unit_gram :
    (Fine.wordsFlatRange (Y.jLiftCutPull Dm n h)).unit ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Fine.wordsFlatRange (Y.jLiftCutPull Dm n h)).unit = Y.jLiftCutGram Dm n h • 𝟙 _ := by
  have g := Detectors.Alpha.LiftPairLaws.unit_gram (Y.jLiftCutLaws Dm n h)
    (Detectors.Alpha.lstate_gram (PLiftY) (PFixY) true (Detectors.Alpha.UnitRealization.unit_norm ((UReal) true)))
    (Detectors.Alpha.lstate_gram (PLiftY) (PFixY) false (Detectors.Alpha.UnitRealization.unit_norm ((UReal) false)))
  have g' := congrArg InducedCategory.Hom.hom g
  exact g'

/-- **The flat unit of the code on the cut range on the lift word is standard once the flat trace of its projection
is that of `u^* u`** (Lemma 15.17: the squared norm of the whole unit is the dimension). -/
theorem jLiftCutFlatStandard_of_trace
    (hT : (BimCat.mat (Y.jLiftCutPull Dm n h).e.hom).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jLiftCutPull Dm n h).unit.hom ≫ (Y.jLiftCutPull Dm n h).unit.hom)).trace) :
    Fine.RangeFlatStandard (Fine.wordsFlatRange (Y.jLiftCutPull Dm n h)) :=
  Fine.rangeFlatStandard_of_unit_trace _ (Y.jLiftCut_unit_gram Dm n h) hT

/-- **The code on the cut range on the two total-zero lifts in the ambient of words.** -/
abbrev jLiftCutAmb :=
  Detectors.Alpha.liftPairAmb (D := ExtCY) (S := (ExtCY).side) (side := id) (PLiftY) (Y.jLiftCutPull Dm n h)

set_option maxHeartbeats 4000000
/-- **A standard flat unit gives equal closures of the cup of the code on the cut range at every map natural for the
lift detectors** (Lemma 15.17 and its proof). -/
theorem jLiftCutCupClosures_of_flatStandard
    (hstd : Fine.RangeFlatStandard (Fine.wordsFlatRange (Y.jLiftCutPull Dm n h))) :
    ∀ g, (∀ y, (Y.jXs y).Natural g) → (Y.jLiftCutAmb Dm n h).ClosureAt g := by
  intro g hg
  obtain ⟨Us, -⟩ := Y.exists_jUnitSplit
  have a := Detectors.Alpha.liftPairAmb_closures_of_unitSplit (F := cornerRefFrobenius (corner_one Y.O.res))
    (read := ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
      (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read)
    (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (Y.jLiftCutLaws Dm n h) hstd Us g hg
  exact a

set_option maxHeartbeats 200000

/-- **Equal closures for the code on the cut range as an algebra of the self-adjoint ranges of `Tc`.** -/
theorem jBtcCut_cupClosures (hcl : ∀ g, (∀ y, (Y.jXs y).Natural g) → (Y.jLiftCutAmb Dm n h).ClosureAt g) :
    (Y.jBtcCut Dm n h).CupClosures := by
  have a := Detectors.Alpha.liftPairRange_cupClosures (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (Y.jLiftCutLaws Dm n h) hcl
  exact a

variable (hE : Y.JCutWireNat Dm)

/-- **The standard norm at every simple-unit corner of the code on the cut range from its standard flat unit**
(Lemma 15.17). -/
theorem jCutCornerUnitNorm_of_flatStandard
    (hstd : Fine.RangeFlatStandard (Fine.wordsFlatRange (Y.jLiftCutPull Dm n h))) : Y.JCutCornerUnitNorm Dm n h hE := by
  intro o _ _ ω
  have hcl := Y.jBtcCut_cupClosures Dm n h (Y.jLiftCutCupClosures_of_flatStandard Dm n h hstd)
  have a := (Y.jBtcCut Dm n h).cornerAlgebra_closure (o := o) Y.jLiftRanges.tcRangeCentralLetters
    (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2 hcl
  exact unitNorm_of_closure ω _ a

/-- **The standard norm at every simple-unit corner of the code on the cut range from the equality of the flat traces
of its projection and of `u^* u` on the lift word** (Lemma 15.17). -/
theorem jCutCornerUnitNorm_of_trace
    (hT : (BimCat.mat (Y.jLiftCutAlg Dm n h).e.hom).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jLiftCutAlg Dm n h).unit.hom ≫ (Y.jLiftCutAlg Dm n h).unit.hom)).trace) :
    Y.JCutCornerUnitNorm Dm n h hE := by
  have hT' : (BimCat.mat (Y.jLiftCutPull Dm n h).e.hom).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jLiftCutPull Dm n h).unit.hom ≫ (Y.jLiftCutPull Dm n h).unit.hom)).trace := hT
  exact Y.jCutCornerUnitNorm_of_flatStandard Dm n h hE (Y.jLiftCutFlatStandard_of_trace Dm n h hT')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
