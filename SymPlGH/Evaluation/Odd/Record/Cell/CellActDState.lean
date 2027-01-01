module

public import SymPlGH.Evaluation.Odd.Chains.StateCapAct
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart actions of the vacuum blocks carry the product state to the state cut by the position
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position), Lemmas 15.16 and 15.17 (the `C`-actions of the blocks on the
wire letters through the middle pair).

* `RNatCell.cellChart_state`: **the chart of a block carries the product state of the block word to the unit of the
  host followed by the chart of the host letters** (the letter states pass the inclusions into the probes as the probe
  units, and the unscaled unit of the other lift is the unit of its probe);
* `RNatCell.cellActD_state`: **the right `C`-action of a block on `d` carries the product state of `d ⊗ B_b` to the
  state of `d` cut by the position of the cell, times the scale of the chart** (`hostAnchor_ext`,
  `cellRightActD_read`): the premise `hg` of the anchor rule at the position for the action;
* `RNatCell.cellActD_support`: **the action is supported on the cut by the position at its output**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞]

/-- A scalar on the second factor of a product state, before a map out of the product, comes out. -/
theorem state_tensor_smul_comp {A B B' T : 𝒞} (l : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 ⊗ 𝟙_ 𝒞) (t : 𝟙_ 𝒞 ⟶ A) (c : ℂ) (Z : 𝟙_ 𝒞 ⟶ B)
    (P : B ⟶ B') (R : A ⊗ B' ⟶ T) :
    l ≫ (t ⊗ₘ ((c • Z) ≫ P)) ≫ R = c • (l ≫ (t ⊗ₘ (Z ≫ P)) ≫ R) := by
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagCY Notation.EWY Notation.LObjY Notation.LiftsY_2 Notation.VacY Notation.VIY
  Notation.EvY Notation.padIncl Notation.ShcY_ActcY Notation.RlY Notation.AY Notation.RvY Notation.CutY_eY
  Notation.URealY_2 Notation.WCY Notation.AlphY Notation.EDagY Notation.PosEY Notation.cSY

/-- The chart of the block `false` read in the words: the unit of the other lift beside the block, both included into
their probes, then the chart of the host letters and the unitors of the pad. -/
theorem cellChart_hom_false :
    (cellChart Y false).hom = (λ_ _).inv ≫ ((cellUnitWord Y true).hom ▷ _) ≫
      (((VacY) true).ι ⊗ₘ ((VacY) false).ι) ≫ Y.jHostChartL.hom ≫ (cellPadUnitors Y).hom :=
  rfl

/-- The chart of the block `true` read in the words: the block beside the unit of the other lift, both included into
their probes, then the chart of the host letters and the unitors of the pad. -/
theorem cellChart_hom_true :
    (cellChart Y true).hom = (ρ_ _).inv ≫ (_ ◁ (cellUnitWord Y false).hom) ≫
      (((VacY) true).ι ⊗ₘ ((VacY) false).ι) ≫ Y.jHostChartL.hom ≫ (cellPadUnitors Y).hom :=
  rfl

/-- The unit of the host on the two probe letters followed by the chart of the host letters, read in the words. -/
theorem hostLetterUnit_jHostChartL_hom : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
    ((λ_ _).inv ≫ (((ExtCY).side true).probe.unit ⊗ₘ ((ExtCY).side false).probe.unit)) ≫ Y.jHostChartL.hom :=
  rfl

/-- The right `C`-action of a block on `d` read in the words: the chart on the block, then the cap of `d` with
`dᵛ`. -/
theorem cellActD_hom (b : Bool) :
    (cellActD Y b).hom =
      (Detectors.Alpha.aread (AlphY).obj (wireListWord Y [true]) ◁ (cellChart Y b).hom) ≫ (cellRightActD Y).hom :=
  rfl

/-- The product state of `d ⊗ B_b` is the product of the states of `d` and of `B_b`. -/
theorem rstate_wire_block (b : Bool) :
    (AlphY).rstate (wireListWord Y [true] ⊗ blockWord Y b) =
      (λ_ (𝟙_ _)).inv ≫ ((AlphY).rstate (wireListWord Y [true]) ⊗ₘ (AlphY).rstate (blockWord Y b)) :=
  rfl

/-- **The chart of a block carries the product state of the block word to the unit of the host on the two probe
letters followed by the chart of the host letters and the unitors of the pad** (Section 15): the letter state passes
the inclusion into the probe as the probe unit, and the unscaled unit of the other lift followed by its inclusion is
the unit of its probe. -/
theorem cellChart_state (b : Bool) :
    (AlphY).rstate (blockWord Y b) ≫ (cellChart Y b).hom =
      (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ≫ (cellPadUnitors Y).hom := by
  have hst : ∀ x, (AlphY).rstate (blockWord Y x) ≫ ((VacY) x).ι = ((ExtCY).side x).probe.unit :=
    fun x => ((VacY) x).state
  have hun : ∀ x, ((ExtCY).side x).probe.unit ≫ (EDagY).adjoint ((VacY) x).ι ≫ ((VacY) x).ι =
      ((ExtCY).side x).probe.unit := fun x =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((VacY) x).ι) ((VacY) x).unit).trans ((VacY) x).state)
  have hu : ∀ x, (cellUnitWord Y x).hom ≫ ((VacY) x).ι = ((ExtCY).side x).probe.unit :=
    fun x => (Category.assoc _ _ _).trans (hun x)
  cases b
  · have a := Chains.state_whiskerRight_tensor (cellUnitWord Y true).hom ((AlphY).rstate (blockWord Y false))
      ((VacY) true).ι ((VacY) false).ι
    exact (congrArg ((AlphY).rstate (blockWord Y false) ≫ ·) (cellChart_hom_false Y)).trans
      (((reassoc_of% a) (Y.jHostChartL.hom ≫ (cellPadUnitors Y).hom)).trans
        ((whisker_eq _ (eq_whisker (congrArg₂ (· ⊗ₘ ·) (hu true) (hst false)) _)).trans
          ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (cellPadUnitors Y).hom) (hostLetterUnit_jHostChartL_hom Y)).symm))))
  · have a := Chains.state_whiskerLeft_tensor ((AlphY).rstate (blockWord Y true)) (cellUnitWord Y false).hom
      ((VacY) true).ι ((VacY) false).ι
    exact (congrArg ((AlphY).rstate (blockWord Y true) ≫ ·) (cellChart_hom_true Y)).trans
      (((reassoc_of% a) (Y.jHostChartL.hom ≫ (cellPadUnitors Y).hom)).trans
        ((whisker_eq _ (eq_whisker (congrArg₂ (· ⊗ₘ ·) (hst true) (hu false)) _)).trans
          ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (cellPadUnitors Y).hom) (hostLetterUnit_jHostChartL_hom Y)).symm))))

/-- **The right `C`-action of a block on `d` carries the product state of `d ⊗ B_b` to the state of `d` cut by the
position of the cell, times the scale of the chart** (Lemmas 15.16 and 15.17): the chart carries the block state to the
scaled coevaluation of `W Wᵛ` cut by the position on both sides (`hostAnchor_ext`), and the cap of `d` with `dᵛ`
contracts it with the state of `d` by the snake identity. -/
theorem cellActD_state (b : Bool) :
    (AlphY).rstate (wireListWord Y [true] ⊗ blockWord Y b) ≫ (cellActD Y b).hom =
      ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [true]) := by
  have hc := cellChart_state Y b
  have hA := hostAnchor_ext Y
  have hR := cellRightActD_read Y
  have hsn := ChainData.snake_Wd_adj (D := ExtCY)
  have k := Chains.state_capAct_cut ((EDagY).adjoint (ExtCY).cap) ((EDagY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellRightActD Y).hom hR ((AlphY).rstate (wireListWord Y [true]))
  have e1 : (AlphY).rstate (wireListWord Y [true] ⊗ blockWord Y b) ≫ (cellActD Y b).hom =
      (λ_ (𝟙_ _)).inv ≫ ((AlphY).rstate (wireListWord Y [true]) ⊗ₘ
        ((AlphY).rstate (blockWord Y b) ≫ (cellChart Y b).hom)) ≫ (cellRightActD Y).hom := by
    refine (congrArg (· ≫ (cellActD Y b).hom) (rstate_wire_block Y b)).trans
      ((congrArg (_ ≫ ·) (cellActD_hom Y b)).trans ?_)
    simp only [Category.assoc, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))
  have hcA := hc.trans (congrArg (· ≫ (cellPadUnitors Y).hom) hA)
  have g := state_tensor_smul_comp (λ_ (𝟙_ _)).inv ((AlphY).rstate (wireListWord Y [true])) (cSY)
    ((EDagY).adjoint (ExtCY).cap ≫ lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true) ≫
      ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)) (cellPadUnitors Y).hom (cellRightActD Y).hom
  exact e1.trans ((whisker_eq _ (eq_whisker (congrArg (_ ⊗ₘ ·) hcA) _)).trans
    (g.trans ((congrArg ((cSY) • ·) k).trans (Linear.smul_comp _ _ _ _ _ _).symm)))

/-- **The right `C`-action of a block on `d` is supported on the cut by the position of the cell at its output**
(Lemma 15.17): read in the bimodules it is the right action of `W Wᵛ` through a scaled chart into the cut pair
(`cellActDW_eq`), which the position fixes on the right (`BimCat.chartRightAct_cut_support`). -/
theorem cellActD_support (b : Bool) :
    (cellActD Y b).hom ≫ ract (PosEY) _ = (cellActD Y b).hom := by
  have hA := Y.cellActDW_eq b
  have hS := (BimCat.chartRightAct_cut_support _ _ _ _ _
    (((Y.cellBlockRange b ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart)) (Y.cellUnitScale (!b))).1
  have hX : (cellActD Y b).hom.hom =
      ((ρ_ (BimCat.dualObj (WCY))).hom ▷ RlY ((LiftsY) b).range) ≫ Y.cellActDW b ≫
        (ρ_ (BimCat.dualObj (WCY))).inv := by
    unfold cellActDW
    simp only [Category.assoc, MonoidalCategory.hom_inv_whiskerRight_assoc]
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Iso.hom_inv_id _).symm)
  have hXA := hX.trans (whisker_eq _ (eq_whisker hA _))
  have hN := ract_natural (eY) (ρ_ (BimCat.dualObj (WCY))).inv
  apply InducedCategory.hom_ext
  refine (InducedCategory.comp_hom _ _).trans ((whisker_eq _ (ract_posE_hom Y _)).trans ?_)
  refine (eq_whisker hXA _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _ hN.symm)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ?_
  exact (whisker_eq _ (eq_whisker hS _)).trans hXA.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
