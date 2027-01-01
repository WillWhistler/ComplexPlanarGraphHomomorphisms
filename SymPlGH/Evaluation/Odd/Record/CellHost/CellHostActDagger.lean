module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartActDagger
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartRecordStar
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the uncut host on `d` through the chart of the host letters is a dagger action (Lemma 15.17)

Lemma 15.17, Lemma 15.16 (the
vacuum of the host), Section 15 (the middle pair acts on `d` on the right).

At the cell, `d = cw true` is the one-letter word `[true]`, read as `Wᵛ ⊗ 𝟙`; the uncut host `U` (the twisted vacuum)
maps into the word of the two probes by the inclusion `ι` of the vacuum letters, and the chart of the host letters
`χ = jHostChartL ≫ cellPadUnitors` maps the probes into the middle pair, so that `ι χ` reads as the chart `ψ` of the
twisted vacuum followed by the unitors padding `W Wᵛ`:

* `Structure.actAdjoint_padRight`: a dagger action of `H` on `S` stays a dagger action on `S ⊗ 𝟙` between the right
  unitors;
* `RNatCell.cellHostAct_adjoint_bim`: **the action `(1 ⊗ ψ pad) rightActD` of the twisted vacuum on `Wᵛ ⊗ 𝟙` inserts
  the copairing `η₀ m₀*` and acts**, read in the bimodules (`cellVacChart_act_adjoint`, `cellRightActD_bim`);
* `RNatCell.cellHostAct_adjoint`: **the same for the map of words `(d ◁ ι χ) ≫ cellRightActD`** with the dagger of the
  words of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (D : MonoidalDagger C)

/-- **A dagger action stays a dagger action between the right unitors**: if the adjoint of `T₀ : S ⊗ H → S` inserts
`γ` and acts, so does the adjoint of `(ρ ⊗ 1) T₀ ρ⁻¹ : (S ⊗ 𝟙) ⊗ H → S ⊗ 𝟙`. -/
theorem actAdjoint_padRight {S H : C} (T₀ : S ⊗ H ⟶ S) (γ : 𝟙_ C ⟶ H ⊗ H)
    (h : D.adjoint T₀ = (ρ_ S).inv ≫ (S ◁ γ) ≫ (α_ S H H).inv ≫ (T₀ ▷ H)) :
    D.adjoint (((ρ_ S).hom ▷ H) ≫ T₀ ≫ (ρ_ S).inv) =
      (ρ_ (S ⊗ 𝟙_ C)).inv ≫ ((S ⊗ 𝟙_ C) ◁ γ) ≫ (α_ (S ⊗ 𝟙_ C) H H).inv ≫
        ((((ρ_ S).hom ▷ H) ≫ T₀ ≫ (ρ_ S).inv) ▷ H) := by
  have h1 : D.adjoint (ρ_ S).inv = (ρ_ S).hom := by rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]
  have h2 : D.adjoint ((ρ_ S).hom ▷ H) = (ρ_ S).inv ▷ H := by rw [D.adjoint_whiskerRight, D.adjoint_rightUnitor]
  rw [D.adjoint_comp, D.adjoint_comp, h1, h2, h]
  monoidal

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.HostY_2 Notation.sY Notation.dB
  Notation.LObjY Notation.EDagY Notation.ιP Notation.dA

set_option maxHeartbeats 4000000 in
/-- **The action of the twisted vacuum on `Wᵛ ⊗ 𝟙` through its padded chart is a dagger action**, read in the
bimodules (Lemma 15.17). -/
theorem cellHostAct_adjoint_bim :
    (dB).adjoint (((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ ((ιP) ≫ hostChartPad Y).hom.hom) ≫
        (cellRightActD Y).hom.hom) =
      (ρ_ (BimCat.dualObj (WY) ⊗ 𝟙_ _)).inv ≫
        ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom)) ≫
        (α_ (BimCat.dualObj (WY) ⊗ 𝟙_ _) _ _).inv ≫
        ((((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ ((ιP) ≫ hostChartPad Y).hom.hom) ≫
          (cellRightActD Y).hom.hom) ▷ _) := by
  have hψ : ((ιP) ≫ hostChartPad Y).hom.hom = Y.cellVacChart ≫ (cellPadUnitors Y).hom.hom := by
    have h1 : ((ιP) ≫ hostChartPad Y).hom.hom =
        (ιP).hom.hom ≫ (Y.jHostChartL.hom.hom ≫ (cellPadUnitors Y).hom.hom) := rfl
    refine h1.trans ((congrArg (fun T => (ιP).hom.hom ≫ (T ≫ (cellPadUnitors Y).hom.hom))
      Y.jHostChartL_hom).trans ?_)
    exact (Category.assoc _ _ _).symm
  have e0 := congrArg (fun T => ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ T) ≫ (cellRightActD Y).hom.hom) hψ
  have e1 : ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ (Y.cellVacChart ≫ (cellPadUnitors Y).hom.hom)) ≫
      (cellRightActD Y).hom.hom = ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ Y.cellVacChart) ≫
        (((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ (cellPadUnitors Y).hom.hom) ≫ (cellRightActD Y).hom.hom) :=
    (congrArg (· ≫ (cellRightActD Y).hom.hom) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _)
  have e2 := congrArg (fun T => ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ Y.cellVacChart) ≫ T) Y.cellRightActD_bim
  have e3 : ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ Y.cellVacChart) ≫ ((ρ_ (BimCat.dualObj (WY))).hom ▷ _) ≫
      dualRightAct (WY).dualEv ≫ (ρ_ (BimCat.dualObj (WY))).inv = ((ρ_ (BimCat.dualObj (WY))).hom ▷ _) ≫
        ((BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ dualRightAct (WY).dualEv) ≫ (ρ_ (BimCat.dualObj (WY))).inv := by
    rw [whisker_exchange_assoc]
    simp only [Category.assoc]
  have eT := e0.trans (e1.trans (e2.trans e3))
  refine (congrArg (fun T => (dB).adjoint T) eT).trans
    ((actAdjoint_padRight (dB) _ _ Y.cellVacChart_act_adjoint).trans ?_)
  exact congrArg (fun T => (ρ_ (BimCat.dualObj (WY) ⊗ 𝟙_ _)).inv ≫
    ((BimCat.dualObj (WY) ⊗ 𝟙_ _) ◁ ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom)) ≫
    (α_ (BimCat.dualObj (WY) ⊗ 𝟙_ _) _ _).inv ≫ (T ▷ _)) eT.symm

set_option maxHeartbeats 4000000 in
/-- **The action of the uncut host on `d` through the chart `ι χ` of the host letters is a dagger action**
(Lemma 15.17): the adjoint of `(d ◁ ι χ) ≫ cellRightActD` inserts the copairing `η₀ m₀*` and acts. -/
theorem cellHostAct_adjoint :
    (dA).adjoint ((wireListWord Y [true] ◁ ((ιP) ≫ hostChartPad Y)) ≫ cellRightActD Y) =
      (ρ_ (wireListWord Y [true])).inv ≫ (wireListWord Y [true] ◁ ((Unit₀Y) ≫ (dA).adjoint (Mul₀Y))) ≫
        (α_ (wireListWord Y [true]) _ _).inv ≫
        (((wireListWord Y [true] ◁ ((ιP) ≫ hostChartPad Y)) ≫ cellRightActD Y) ▷ _) := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  exact Y.cellHostAct_adjoint_bim

end RNatCell

end SymPlGH.Evaluation.Odd.Record
