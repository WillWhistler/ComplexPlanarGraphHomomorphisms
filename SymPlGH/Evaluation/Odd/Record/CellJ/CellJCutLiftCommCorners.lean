module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutLiftLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfCross
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftCommCorners
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Braided commutative corners of the code on the cut range give `JCutLiftComm` (Lemma 15.17)

See Lemma 15.17.

* `jCutCornerAlg`, `JCutCornersComm`: the algebra of the code on the cut range at a simple-unit corner of the natural
  component of the lift detectors, and its braided commutativity at every such corner;
* `pairCross_jLiftCut_mul`: then the cable of the four crossings of the lifts fixes the product of the code on the lift
  word (the corners of a split of the unit into simple units sum to the unit);
* `jCutLiftComm_of_corners`, `cellsJCutLiftComm_of_corners`: **the crossing of the lift word fixes the carried product
  of the code on the cut range**, at every cell and every choice of its laws.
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

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hE : Y.JCutWireNat Dm)

/-- **The algebra of the code on the cut range at a simple-unit corner** of the natural component of the lift
detectors. -/
abbrev jCutCornerAlg (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)] :=
  (Y.jBtcCut Dm n h).cornerAlgebra (o := o) (Z := Y.jLiftRanges.tcRangeCentralLetters)
    (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2

/-- **The algebra of the code on the cut range is braided commutative at every simple-unit corner.** -/
def JCutCornersComm : Prop :=
  ∀ (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)], SimpleUnit (tcDagger Y.jXs Y.jGens) o →
      (β_ (Y.jCutCornerAlg Dm n h hE o).obj (Y.jCutCornerAlg Dm n h hE o).obj).hom ≫
          (Y.jCutCornerAlg Dm n h hE o).mul = (Y.jCutCornerAlg Dm n h hE o).mul

set_option maxHeartbeats 940000 in
/-- **The cable of the crossings of the lifts fixes the product of the code on the cut range on the lift word** when
its corner algebras are braided commutative. -/
theorem pairCross_jLiftCut_mul (hc : Y.JCutCornersComm Dm n h hE) :
    Codes.pairSelfCross
        (Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := id)
          (fun k => ((UReal) k).toReal) (PLiftY) true true)
        (Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := id)
          (fun k => ((UReal) k).toReal) (PLiftY) false true)
        (Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := id)
          (fun k => ((UReal) k).toReal) (PLiftY) true false)
        (Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := id)
          (fun k => ((UReal) k).toReal) (PLiftY) false false) ≫
      (Y.jLiftCutPull Dm n h).mul = (Y.jLiftCutPull Dm n h).mul := by
  obtain ⟨Us, -⟩ := Y.exists_jUnitSplit
  have : ∀ i, Fact (UnitProj (tcDagger Y.jXs Y.jGens) (Us.o i)) := fun i => ⟨(Us.simple i).proj⟩
  have hT := (Y.jBtcCut Dm n h).crossing_mul_of_corners Y.jLiftRanges.tcRangeCentralLetters
    (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2 Us.o Us.sum
    (fun i => hc (Us.o i) (Us.simple i))
  have hL := Detectors.Alpha.liftPair_cable_mul (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY)
      (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY) (PSymmY) (Y.jLiftCutLaws Dm n h) hT
  have hE' := Detectors.Alpha.ent_liftPairCross_hom (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract)
      (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY) (PSymmY) (x₁ := true) (x₂ := false)
  have k := (congrArg (fun z => z ≫ (Y.jLiftCutPull Dm n h).mul) hE').symm.trans hL
  exact k

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The crossing of the lift word fixes the carried product of the code on the cut range** when its corner algebras
are braided commutative. -/
theorem jCutLiftSelf_mul_of_corners (hc : Y.JCutCornersComm Dm n h hE) :
    Y.jCutLiftSelf Dm n h hs hE ≫ Y.jCutLiftMul Dm n h hs hE = Y.jCutLiftMul Dm n h hs hE := by
  have h1 := Y.pairCross_jLiftCut_mul Dm n h hE hc
  have h2 := Y.jLiftCut_mul_eq Dm n h
  have h3 := comp_eq_of_smul _ (Y.jScale_ne h.n_pos) h2 h1
  have h4 := Y.jCutLiftSelf_pairCross Dm n h hs hE
  exact (congrArg (fun z => z ≫ Y.jCutLiftMul Dm n h hs hE) h4).trans h3

/-- **The code on the cut range is braided commutative on the lift word** (Lemma 15.17) when its corner algebras are. -/
theorem jCutLiftComm_of_corners (hc : Y.JCutCornersComm Dm n h hE) : Y.JCutLiftComm Dm n h hs hE :=
  congrArg (fun z => (Y.jCutLiftProj Dm ⊗ₘ Y.jCutLiftProj Dm) ≫ z) (Y.jCutLiftSelf_mul_of_corners Dm n h hE hs hc)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
