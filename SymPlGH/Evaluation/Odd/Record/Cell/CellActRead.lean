module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartActCut
public import SymPlGH.Evaluation.Odd.Chains.WireActRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The C-actions of the blocks on the wire letters, read in the bimodules, and the cut actions (Lemma 15.17)

Lemma 15.17 (the C-legs act through the middle pair by the left action on `S` and the right
action on `Sᵛ`), Lemma 15.17 (the operation at the middle position is the operation on the cut letter).

At the cell, for the block `b` with chart leg `F_b = (w_b ≫ ι) ≫ E ≫ χ` and scale `κ_b = √|S_{b'}|`:

* `RNatCell.cellLeftActDv_read`, `RNatCell.cellRightActD_read`: the caps of the middle pair on the words of the wire
  are `dualLeftAct ev`, `dualRightAct ev` of the cap `ev = cup^*` between the unitors;
* `RNatCell.cellActDvW_eq`, `RNatCell.cellActDW_eq`: **the left action of the block on `W` and its right action on
  `Wᵛ`, read in the bimodules between the unitors, are `((κ_b • (F_b ≫ ι_pad)) ▷ W) ≫ dualLeftAct ev_W` and
  `(Wᵛ ◁ (κ_b • (F_b ≫ ι_pad))) ≫ dualRightAct ev_W`**;
* `RNatCell.cellTurnDvW_eq`, `RNatCell.cellTurnDW_eq`: the turned actions read between the unitors;
* `RNatCell.cellHostTurnedRight_sandwich`, `RNatCell.cellHostTurnedLeft_sandwich`: **the turned actions of the host
  on `W` and on `Wᵛ` are the cut actions at the position of the cell**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagCY Notation.EWY Notation.LObjY Notation.LiftsY_2 Notation.VacY Notation.VIY
  Notation.EvY Notation.padIncl Notation.ShcY_ActcY Notation.RlY Notation.AY Notation.RvY Notation.CutY_eY
  Notation.URealY_2 Notation.WCY Notation.AlphY

/-- The cap of the wire is the adjoint of its cup, `cupWire^* = (Wᵛ ◁ ρ) ev`. -/
theorem cellCapWireT_eq : (EDagCY).adjoint (cupWire Y) =
    ((((ExtCY).Wd ◁ (ρ_ (ExtCY).W).hom) ≫ (EDagCY).adjoint (ExtCY).cup :
      (ExtCY).Wd ⊗ ((ExtCY).W ⊗ 𝟙_ _) ⟶ 𝟙_ _)) :=
  (LiftDagger.adjoint_comp' (EDagCY) (ExtCY).cup ((ExtCY).Wd ◁ (ρ_ (ExtCY).W).inv)).trans
    (congrArg (· ≫ (EDagCY).adjoint (ExtCY).cup)
      ((LiftDagger.adjoint_whiskerLeft' (EDagCY) (ExtCY).Wd (ρ_ (ExtCY).W).inv).trans
        (congrArg ((ExtCY).Wd ◁ ·) (LiftDagger.adjoint_rightUnitor_inv (EDagCY) (ExtCY).W))))

/-- The adjoint of the realization of a one-letter word of the wire is its inverse. -/
theorem cellWireOne_adjoint (b : Bool) :
    (EDagCY).adjoint ((AlphY).rincl (wireListWord Y [b])) = (ExtCY).wireOneInv b := by
  have h1 : (EDagCY).adjoint ((AlphY).rincl (wireListWord Y [b])) ≫ (AlphY).rincl (wireListWord Y [b]) = 𝟙 _ :=
    rproj_wire Y (wireListWord_wire Y [b])
  have h2 : (AlphY).rincl (wireListWord Y [b]) ≫ (ExtCY).wireOneInv b = 𝟙 _ := (ExtCY).wireOne_inv b
  exact (Category.comp_id _).symm.trans ((congrArg ((EDagCY).adjoint ((AlphY).rincl (wireListWord Y [b])) ≫ ·)
    h2.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ExtCY).wireOneInv b) h1).trans
      (Category.id_comp _))))

/-- **The left cap of the middle pair at the cell** as the explicit map of the words of the wire. -/
theorem cellLeftActDv_hom_eq : (cellLeftActDv Y).hom =
    (((((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫ ((ExtCY).appendIso [false] [true]).inv) ⊗ₘ
        (ExtCY).wireOne false) ≫ ((ExtCY).appendIso ([false] ++ [true]) [false]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_leftActDv Y)) ≫
      ((((ExtCY).appendIso [false] [true, false]).hom ≫
          (𝟙 ((ExtCY).wordObj [false]) ⊗ₘ (((ExtCY).Wd ◁ (ρ_ (ExtCY).W).hom) ≫ (EDagCY).adjoint (ExtCY).cup :
          (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [])) ≫
        ((ExtCY).appendIso [false] []).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dvL Y)).symm ≫ (ExtCY).wireOneInv false))) := by
  have a := congrArg (fun t => (((((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫
      ((ExtCY).appendIso [false] [true]).inv) ⊗ₘ
        (ExtCY).wireOne false) ≫ ((ExtCY).appendIso ([false] ++ [true]) [false]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_leftActDv Y)) ≫
      ((((ExtCY).appendIso [false] [true, false]).hom ≫ (𝟙 ((ExtCY).wordObj [false]) ⊗ₘ t) ≫
        ((ExtCY).appendIso [false] []).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dvL Y)).symm ≫
          (EDagCY).adjoint ((AlphY).rincl (wireListWord Y [false]))))))
    (cellCapWireT_eq Y)
  have b := congrArg (fun t => (((((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫
      ((ExtCY).appendIso [false] [true]).inv) ⊗ₘ
        (ExtCY).wireOne false) ≫ ((ExtCY).appendIso ([false] ++ [true]) [false]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_leftActDv Y)) ≫
      ((((ExtCY).appendIso [false] [true, false]).hom ≫
          (𝟙 ((ExtCY).wordObj [false]) ⊗ₘ (((ExtCY).Wd ◁ (ρ_ (ExtCY).W).hom) ≫ (EDagCY).adjoint (ExtCY).cup :
          (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [])) ≫
        ((ExtCY).appendIso [false] []).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dvL Y)).symm ≫ t))))
    (cellWireOne_adjoint Y false)
  exact a.trans b

/-- **The right cap of the middle pair at the cell** as the explicit map of the words of the wire. -/
theorem cellRightActD_hom_eq : (cellRightActD Y).hom =
    (((ExtCY).wireOne true ⊗ₘ (((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫
        ((ExtCY).appendIso [false] [true]).inv)) ≫ ((ExtCY).appendIso [true] ([false] ++ [true])).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫
      ((((ExtCY).appendIso [true, false] [true]).hom ≫ ((((ExtCY).Wd ◁ (ρ_ (ExtCY).W).hom) ≫
          (EDagCY).adjoint (ExtCY).cup :
          (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj []) ⊗ₘ 𝟙 ((ExtCY).wordObj [true])) ≫
        ((ExtCY).appendIso [] [true]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm ≫ (ExtCY).wireOneInv true))) := by
  have a := congrArg (fun t => (((ExtCY).wireOne true ⊗ₘ (((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫
        ((ExtCY).appendIso [false] [true]).inv)) ≫ ((ExtCY).appendIso [true] ([false] ++ [true])).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫
      ((((ExtCY).appendIso [true, false] [true]).hom ≫ (t ⊗ₘ 𝟙 ((ExtCY).wordObj [true])) ≫
        ((ExtCY).appendIso [] [true]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm ≫
          (EDagCY).adjoint ((AlphY).rincl (wireListWord Y [true]))))))
    (cellCapWireT_eq Y)
  have b := congrArg (fun t => (((ExtCY).wireOne true ⊗ₘ (((ExtCY).wireOne false ⊗ₘ (ExtCY).wireOne true) ≫
        ((ExtCY).appendIso [false] [true]).inv)) ≫ ((ExtCY).appendIso [true] ([false] ++ [true])).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫
      ((((ExtCY).appendIso [true, false] [true]).hom ≫ ((((ExtCY).Wd ◁ (ρ_ (ExtCY).W).hom) ≫
          (EDagCY).adjoint (ExtCY).cup :
          (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj []) ⊗ₘ 𝟙 ((ExtCY).wordObj [true])) ≫
        ((ExtCY).appendIso [] [true]).inv) ≫
      (eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm ≫ t))))
    (cellWireOne_adjoint Y true)
  exact a.trans b

/-- **The left cap of the middle pair at the cell** is `dualLeftAct ev` between the unitors. -/
theorem cellLeftActDv_read :
    (((ρ_ (ExtCY).W).inv ⊗ₘ (ρ_ (ExtCY).Wd).inv) ▷ ((ExtCY).W ⊗ 𝟙_ _)) ≫ (cellLeftActDv Y).hom =
      (((ExtCY).W ⊗ (ExtCY).Wd) ◁ (ρ_ (ExtCY).W).hom) ≫ dualLeftAct ((EDagCY).adjoint (ExtCY).cup) ≫
        (ρ_ (ExtCY).W).inv :=
  (congrArg ((((ρ_ (ExtCY).W).inv ⊗ₘ (ρ_ (ExtCY).Wd).inv) ▷ ((ExtCY).W ⊗ 𝟙_ _)) ≫ ·)
    (cellLeftActDv_hom_eq Y)).trans ((ExtCY).wireLeftCap_read ((EDagCY).adjoint (ExtCY).cup)
      (rword_leftActDv Y) (rword_dvL Y).symm)

/-- **The right cap of the middle pair at the cell** is `dualRightAct ev` between the unitors. -/
theorem cellRightActD_read :
    (((ExtCY).Wd ⊗ 𝟙_ _) ◁ ((ρ_ (ExtCY).W).inv ⊗ₘ (ρ_ (ExtCY).Wd).inv)) ≫ (cellRightActD Y).hom =
      ((ρ_ (ExtCY).Wd).hom ▷ ((ExtCY).W ⊗ (ExtCY).Wd)) ≫ dualRightAct ((EDagCY).adjoint (ExtCY).cup) ≫
        (ρ_ (ExtCY).Wd).inv :=
  (congrArg ((((ExtCY).Wd ⊗ 𝟙_ _) ◁ ((ρ_ (ExtCY).W).inv ⊗ₘ (ρ_ (ExtCY).Wd).inv)) ≫ ·)
    (cellRightActD_hom_eq Y)).trans ((ExtCY).wireRightCap_read ((EDagCY).adjoint (ExtCY).cup)
      (rword_rightActD Y) (rword_dR Y).symm)

set_option maxHeartbeats 300000 in
/-- The cap of the wire, read in the bimodules, is the evaluation of the cell letter. -/
theorem cellCupAdj_hom : ((EDagCY).adjoint (ExtCY).cup).hom = (WCY).dualEv := by
  have hc : (ExtCY).cup.hom = BimCat.bimMonoidalDagger.adjoint (WCY).dualEv := by
    change 𝟙 _ ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  exact (congrArg BimCat.bimMonoidalDagger.adjoint hc).trans (BimCat.bimMonoidalDagger.adjoint_adjoint _)

/-- **The right cap of the middle pair, read in the bimodules**, is `dualRightAct ev_W` between the unitors. -/
theorem cellRightActD_bim :
    ((BimCat.dualObj (WCY) ⊗ 𝟙_ _) ◁ (cellPadUnitors Y).hom.hom) ≫ (cellRightActD Y).hom.hom =
      ((ρ_ (BimCat.dualObj (WCY))).hom ▷ (WCY ⊗ BimCat.dualObj (WCY))) ≫ dualRightAct (WCY).dualEv ≫
        (ρ_ (BimCat.dualObj (WCY))).inv := by
  have a : ((BimCat.dualObj (WCY) ⊗ 𝟙_ _) ◁ (cellPadUnitors Y).hom.hom) ≫ (cellRightActD Y).hom.hom =
      ((ρ_ (BimCat.dualObj (WCY))).hom ▷ (WCY ⊗ BimCat.dualObj (WCY))) ≫
        dualRightAct ((EDagCY).adjoint (ExtCY).cup).hom ≫ (ρ_ (BimCat.dualObj (WCY))).inv :=
    congrArg InducedCategory.Hom.hom (Y.cellRightActD_read)
  exact a.trans (congrArg (fun e => ((ρ_ (BimCat.dualObj (WCY))).hom ▷ (WCY ⊗ BimCat.dualObj (WCY))) ≫
    dualRightAct e ≫ (ρ_ (BimCat.dualObj (WCY))).inv) Y.cellCupAdj_hom)

/-- **The left `C`-action of the block `b` on `W`**, read in the bimodules between the unitors. -/
def cellActDvW (b : Bool) : RlY ((LiftsY) b).range ⊗ WCY ⟶ WCY :=
  (RlY ((LiftsY) b).range ◁ (ρ_ (WCY)).inv) ≫ (cellActDv Y b).hom.hom ≫ (ρ_ (WCY)).hom

/-- **The right `C`-action of the block `b` on `Wᵛ`**, read in the bimodules between the unitors. -/
def cellActDW (b : Bool) : BimCat.dualObj (WCY) ⊗ RlY ((LiftsY) b).range ⟶ BimCat.dualObj (WCY) :=
  ((ρ_ (BimCat.dualObj (WCY))).inv ▷ RlY ((LiftsY) b).range) ≫ (cellActD Y b).hom.hom ≫
    (ρ_ (BimCat.dualObj (WCY))).hom

/-- **The right action of the block `b` on `Wᵛ` is the action of `W Wᵛ` through its chart** (Lemma 15.17):
`(Wᵛ ◁ (κ_b • (F_b ≫ ι_pad))) ≫ dualRightAct ev_W`. -/
theorem cellActDW_eq (b : Bool) : Y.cellActDW b =
    (BimCat.dualObj (WCY) ◁ (Y.cellUnitScale (!b) • (((Y.cellBlockRange b ≫ (VIY).hom) ≫ (EvY).hom ≫
        Y.jHostChart) ≫ (padIncl)))) ≫ dualRightAct (WCY).dualEv :=
  chartRightAct_unitors (P := RlY ((LiftsY) b).range) (W := WCY) (Wd := BimCat.dualObj (WCY))
    (((Y.cellBlockRange b ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ≫
        (padIncl)) (cellPadUnitors Y).hom.hom (Y.cellChart b).hom.hom _ (Y.cellChart_hom b)
    (cellRightActD Y).hom.hom (WCY).dualEv Y.cellRightActD_bim

end RNatCell

end SymPlGH.Evaluation.Odd.Record
