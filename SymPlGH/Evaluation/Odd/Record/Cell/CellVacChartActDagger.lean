module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCupIntertwine
public import SymPlGH.Evaluation.Odd.Structure.ChartActDagger
public import SymPlGH.Evaluation.Odd.Chains.EndRightActDagger
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the twisted vacuum on `Wᵛ` through its chart is a dagger action (Lemma 15.17)

Lemma 15.17 (the range is
adjoint-closed), Section 15.

* `EndAlgebra.chartAct_adjoint_smul`: for an algebra `E = M Mᵛ` with the snake identity on `Mᵛ`, a chart `ψ : H → E`
  carrying the cup `u mul*` of `E` across the legs to a copairing `γ` of `H`, and a real scale `r`, **the adjoint of
  the action `(1 ⊗ ψ) (r • rightAct)` of `H` on `Mᵛ` inserts `γ` and acts**;
* `RNatCell.cellVacChart_act_adjoint`: **at the cell, the action `(1 ⊗ ψ) (dualRightAct ev_W)` of the twisted vacuum
  on `Wᵛ` through its chart `ψ` inserts the copairing `η₀ m₀*` of the twisted vacuum and acts**
  (`cellVacChart_cup_intertwine`, `ev_W = s • ev` of `W.dualEnd s`, `s` real).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- **The action of `H` on `Mᵛ` through a chart carrying the cup across the legs is a dagger action**, for any real
multiple of the right action of `E`. -/
theorem chartAct_adjoint_smul (hsd : A.SnakeDual) {H : C} (ψ : H ⟶ A.M ⊗ A.Md) (γ : 𝟙_ C ⟶ H ⊗ H)
    (hγ : (A.unit ≫ d.adjoint A.mul) ≫ ((A.M ⊗ A.Md) ◁ d.adjoint ψ) = γ ≫ (ψ ▷ H)) (r : ℂ) (hr : star r = r) :
    d.adjoint ((A.Md ◁ ψ) ≫ (r • A.rightAct)) =
      (ρ_ A.Md).inv ≫ (A.Md ◁ γ) ≫ (α_ A.Md H H).inv ≫ (((A.Md ◁ ψ) ≫ (r • A.rightAct)) ▷ H) := by
  have hρ := A.rightAct_adjoint A.unit hsd
  have hγ' : (A.unit ≫ d.adjoint A.mul) ≫ ((A.M ⊗ A.Md) ◁ d.adjoint (𝟙 H ≫ ψ)) = γ ≫ (ψ ▷ H) := by
    rw [Category.id_comp]; exact hγ
  have h := Structure.chartAct_adjoint_vac d A.rightAct ψ (𝟙 H) _ γ hρ hγ'
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [Linear.comp_smul, LinearMap.map_smulₛₗ, h, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul]
  congr 1

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains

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

set_option maxHeartbeats 4000000 in
/-- **The action of the twisted vacuum on `Wᵛ` through its chart is a dagger action** (Lemma 15.17): the adjoint of
`(1 ⊗ ψ) (dualRightAct ev_W)` inserts the copairing `η₀ m₀*` of the twisted vacuum and acts. -/
theorem cellVacChart_act_adjoint :
    (dB).adjoint ((BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ dualRightAct (WY).dualEv) =
      (ρ_ (BimCat.dualObj (WY))).inv ≫
        (BimCat.dualObj (WY) ◁ ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom)) ≫
        (α_ (BimCat.dualObj (WY)) _ _).inv ≫
        (((BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ dualRightAct (WY).dualEv) ▷ _) := by
  have hs : sY ≠ 0 := Y.M.cellPairScale_ne
  have hsr : star (sY) = sY := by
    rw [star_mul', hadamardClassScale_adjoint, chartUnitScale_star]
  have e0 : (BimCat.dualEnd (WY) (sY)).rightAct = (sY)⁻¹ • dualRightAct (WY).dualEv :=
    dualRightAct_smul (sY)⁻¹ (WY).dualEv
  have e : dualRightAct (WY).dualEv = sY • (BimCat.dualEnd (WY) (sY)).rightAct := by
    rw [e0]
    exact (smul_inv_smul₀ hs _).symm
  have hγ : ((BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul) ≫
      (_ ◁ (dB).adjoint Y.cellVacChart) = ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom) ≫ (Y.cellVacChart ▷ _) :=
    (Category.assoc _ _ _).trans (Y.cellVacChart_cup_intertwine.trans (Category.assoc _ _ _).symm)
  have h := (BimCat.dualEnd (WY) (sY)).chartAct_adjoint_smul (BimCat.dualEnd_snakeDual hs) Y.cellVacChart _
    hγ (sY) hsr
  have e' : (BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ dualRightAct (WY).dualEv =
      (BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ (sY • (BimCat.dualEnd (WY) (sY)).rightAct) :=
    congrArg (fun T => (BimCat.dualObj (WY) ◁ Y.cellVacChart) ≫ T) e
  refine (congrArg (fun T => (dB).adjoint T) e').trans (h.trans ?_)
  exact congrArg (fun T => (ρ_ (BimCat.dualObj (WY))).inv ≫
    (BimCat.dualObj (WY) ◁ ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom)) ≫
    (α_ (BimCat.dualObj (WY)) _ _).inv ≫ (T ▷ _)) e'.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
