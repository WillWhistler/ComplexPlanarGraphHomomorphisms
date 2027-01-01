module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSortMulUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSortPremises
public import SymPlGH.Evaluation.Odd.Record.CellsJBaseInputs
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutScale
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The place actions of the comparison codes on the cut range at every cell (Lemma 15.17)

Lemma 15.17 (the product; the unit `ι ⊗ ι`), Lemma 15.17 (the two legs act on the pair in
the middle), Lemma 15.17.

At every cell, with the laws of the comparison code on the cut range from the inputs at the cell
(`cellsJCutLawInputs_of`), both comparison codes act by places through the legs of the chart of the host letters
scaled by `jCutScale` (`cellsJCutPlaceActions`), from `RNatCell.jCutSort_scaledPlaceActions_unitNorm`: the passages
through `V` are the restricted passages through `W`, the realized codes and their bridges, the pin naturality of the
passage through `Wᵛ` and the literal rows at the copied pair are those of the code on the cut range, the unit law of
the point action is `jCutSort_pointTheta_unit_at`, and the product at the copied pair restricts at the copied pin
(`RNatCell.JCutHBridge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y Notation.RawY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) (hper : 2 < period)
open scoped Notation.RgY Notation.DtC_KC

/-- **The product at the copied pair restricts at the copied pin** (Lemma 15.17): the contraction of the product of
the code on the cut range against the isometry on both code indices at the copied pin is that of the scaled pin action
on the passage (the input `hbridge` of `jCutSort_scaledPlaceActions_unitNorm`). -/
structure JCutHBridge (hw : ∀ j, ((DtC) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) : Prop where
  bridge : ∀ (i : Fin 2) (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : (KC).codeR.H),
    ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
        ∑ w, (KC).embR w y₂ * jMulQ Y (KC) (JCRY Dm) (hw i) ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y)
          (y₁, w) =
      ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
        ∑ w, (KC).embR w y₂ * (Y.jCutPlaceScale n • cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i)))
          ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y) (y₁, w)

end RNatCell

set_option quotPrecheck false
set_option linter.unusedVariables false

set_option hygiene false in
local notation "JD" => (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell)

set_option hygiene false in
local notation "SCc" => (RNatCell.cellSorts cell cell.gradeLetterDataOld cell.centreLetterDataOld
  (jCutCompEvery (cellsJCutCompData_of cellsJCutLawInputs_of) C hs finite roots pair S cell))

set_option hygiene false in
local notation "BaseC" => (cellCodes cell (RNatCell.sortsLeft cell (two_lt_two_pow hs) SCc))

set_option hygiene false in
local notation "LbC" => (cellsJBaseCrossLaws (cellsJCutCompData_of cellsJCutLawInputs_of) C hs finite roots pair S cell)

set_option hygiene false in
local notation "HWB" => (cells_j_legs_words_base (cellsJCutCompData_of cellsJCutLawInputs_of) C hs finite roots pair S cell)

set_option hygiene false in
local notation "DtO" => (cell.oldCodes (two_lt_two_pow hs) (cell.jCutComp (JD).Dm (JD).n (JD).h (JD).hs (JD).hE))

set_option hygiene false in
local notation "HWO" => (cells_j_legs_words_old C hs finite roots pair S cell)

/-- **The opened words of the comparison codes on the cut range at every cell**, read through the codes of the sorts
of the comparison codes of the laws at the cell. -/
theorem cells_j_legs_words_old :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JLegsWords (DtO) :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **The comparison codes on the cut range act by places through the scaled legs at every cell** (Lemma 15.17):
with the laws of the code from the inputs at the cell, when the product at the copied pair restricts at the copied
pin (`hbr`), both comparison codes act by places through the legs of the chart of the host letters scaled by
`jCutScale`. -/
theorem cellsJCutPlaceActions
    (hbr :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JCutHBridge (JD).Dm (JD).n (JD).h (JD).hs (JD).hE (two_lt_two_pow hs) (HWO)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2),
          ((openedNewCodes BaseC (LbC)).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
            (openedPointAction BaseC (LbC) (fun j x => RNatCell.jCutScale (JD) •
              cell.cellLegsAct BaseC cell.jHostChartW (HWB) j x) j) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell j
  have L' : CrossLaws (DtO) := by
    kernel_exact (LbC)
  have a := RNatCell.jCutSort_scaledPlaceActions_unitNorm cell (JD).Dm (JD).n (JD).h (JD).hs (JD).hE
    (two_lt_two_pow hs) L' (HWO) (fun t m => cell.cellCodes_passV _ t m) cell.jCutLawInputsOf.c
    (Dw := cell.jCutLawInputsOf.Dw) (Dc := cell.jCutLawInputsOf.Dc) (by kernel_exact cell.jCutLawInputsOf.facts)
    (hbr C hs finite roots pair S cell).bridge
    (fun i => cell.jCutRealized (JD).Dm (JD).n (JD).h (JD).hs (JD).hE (two_lt_two_pow hs) i)
    (fun i => cell.jCutRealized_bridge (JD).Dm (JD).n (JD).h (JD).hs (JD).hE (two_lt_two_pow hs) i)
    (fun i a b => cell.cellWvCodePass_pin_natural _ L' (RNatSort.comp i) a b)
    (fun i k g u => cell.jCut_pinLiteral (JD).Dm (JD).n (JD).h (JD).hs (JD).hE (two_lt_two_pow hs) i k g u)
    (fun i => cell.jCutSort_pointTheta_unit_at (JD).Dm (JD).n (JD).h (JD).hs (JD).hE (two_lt_two_pow hs) L' i (HWO)) j
  kernel_exact a

end SymPlGH.Evaluation.Odd.Record
