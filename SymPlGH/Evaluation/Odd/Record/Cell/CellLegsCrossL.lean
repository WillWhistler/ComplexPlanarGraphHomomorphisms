module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossOf
public import SymPlGH.Evaluation.Odd.Chains.LeftCapCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left leg of a chart crosses the turned right actions of the blocks when the charts cross (Lemma 15.17)

Lemma 15.17 (the left leg of `J` acts by the left action on `S`; by the opposite and the right trace, a vacuum
returns over the letter, then acts from the left).

The mirror of `CellLegsCrossOf`. At the cell (`RNatCell`), the left leg of a chart fixed by the position on the left of
its output is the left action of `W Wᵛ` on `W` through the cap (`cellLegL_eq_cap`, `cellLegLW_eq_cap`), as is the left
action of every block on `dᵛ` (`cellActDv_eq_cap`). When the strands of the vacuum lifts are natural for the left leg
(`LegsNaturalL`) and the charts cross, `(ψ_b ⊗ χ) m = p_b (χ ⊗ ψ_b) m` (the crossing of `CellLegsCrossOf`), the left leg
commutes with the turned right action of every block on `dᵛ` (`legsCrossBlocksL_of_chartCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2 Notation.PassY Notation.PosEY Notation.EDagY

/-- **The left leg of a chart fixed by the position on the left of its output is the left action through the cap**:
the cut `cellPosL` on the output of `cellLegL` is absorbed. -/
theorem cellLegL_eq_cap {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hcut : χ.hom ≫ lact (PosEY) _ = χ.hom) :
    cellLegL Y χ = (χ ▷ cellW Y) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫
      (ρ_ (cellW Y)).hom := by
  apply InducedCategory.hom_ext
  have hL : (cellLegL Y χ).hom = ((χ ▷ cellW Y) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫
      (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom).hom ≫ lact (PosEY) _ := by
    unfold cellLegL
    simp only [InducedCategory.comp_hom, Category.assoc]
    rfl
  exact hL.trans (Chains.leftCap_lact_absorb χ.hom (cellCapWvW Y).hom (PosEY) hcut)

/-- **The left leg moved to `dᵛ` of a chart fixed by the position on the left of its output** is the left action of
the chart through the cap, moved to `dᵛ` by the unitor. -/
theorem cellLegLW_eq_cap {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hcut : χ.hom ≫ lact (PosEY) _ = χ.hom) :
    Y.cellLegLW χ = (χ ▷ wireListWord Y [false]) ≫ ((cellW Y ⊗ cellWv Y) ◁ (ρ_ (cellW Y)).hom) ≫
      Chains.dualLeftAct (cellCapWvW Y) ≫ (ρ_ (cellW Y)).inv := by
  have h := cellLegL_eq_cap Y χ hcut
  exact (congrArg (fun t => (H ◁ (ρ_ (cellW Y)).hom) ≫ t ≫ (ρ_ (cellW Y)).inv) h).trans
    (Chains.leftCap_unitor_move χ (cellCapWvW Y))

/-- **The left action of the middle pair on `dᵛ`, after the unitors of the one-letter words**, is the left action
through the cap moved by the unitor. -/
theorem cellPad_leftActDv : (cellPadUnitors Y ▷ wireListWord Y [false]) ≫ cellLeftActDv Y =
    ((cellW Y ⊗ cellWv Y) ◁ (ρ_ (cellW Y)).hom) ≫ Chains.dualLeftAct (cellCapWvW Y) ≫ (ρ_ (cellW Y)).inv :=
  InducedCategory.hom_ext (cellLeftActDv_read Y)

/-- **The left action of a block on `dᵛ` is the action through the cap of its chart**, moved by the unitor. -/
theorem cellActDv_eq_cap (b : Bool) : cellActDv Y b =
    (cellChartCore Y b ▷ wireListWord Y [false]) ≫ ((cellW Y ⊗ cellWv Y) ◁ (ρ_ (cellW Y)).hom) ≫
      Chains.dualLeftAct (cellCapWvW Y) ≫ (ρ_ (cellW Y)).inv := by
  exact (congrArg (fun t => (t ▷ wireListWord Y [false]) ≫ cellLeftActDv Y) (cellChart_eq_core Y b)).trans
    (Chains.leftAct_of_pad (cellPadUnitors Y) (cellLeftActDv Y) _ (cellChartCore Y b) (cellPad_leftActDv Y))

/-- **The strands of the vacuum lifts are natural for the left leg of a chart moved to `dᵛ`.** -/
def LegsNaturalL {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : Prop :=
  ∀ b : Bool, (Chains.StrandPassages.X (PassY) b).Natural (Y.cellLegLW χ)

variable {Y}

/-- **The left leg of a chart crosses the turned right actions of the blocks on `dᵛ` when the charts cross**
(Lemma 15.17, the opposite and the right trace): the chart is fixed by the position on the left of its output,
the strands are natural for its left leg moved to `dᵛ`, and `(ψ_b ⊗ χ) m = p_b (χ ⊗ ψ_b) m` with `ψ_b` the chart of the
block and `p_b` the passage of its vacuum strand over `H`. -/
theorem legsCrossBlocksL_of_chartCross {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hcut : χ.hom ≫ lact (PosEY) _ = χ.hom) (hn : Y.LegsNaturalL χ)
    (hc : ∀ b, (cellChartCore Y b ⊗ₘ χ) ≫ cellPairMul Y = (PassY).pass b H ≫ (χ ⊗ₘ cellChartCore Y b) ≫
      cellPairMul Y) :
    Y.LegsCrossBlocksL χ := by
  intro b
  have e := cellLegLW_eq_cap Y χ hcut
  have hnb := (congrArg (fun t => (Chains.StrandPassages.X (PassY) b).Natural t) e).mp (hn b)
  have k := Chains.leftCap_rightLeftComm (Chains.StrandPassages.X (PassY) b) (cellCapWvW Y) (ρ_ (cellW Y)) χ
    (cellChartCore Y b) (hc b) hnb
  have hT : cellTurnDv Y b = (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (blockPassMap Y b false) ≫
      (cellChartCore Y b ▷ wireListWord Y [false]) ≫ ((cellW Y ⊗ cellWv Y) ◁ (ρ_ (cellW Y)).hom) ≫
        Chains.dualLeftAct (cellCapWvW Y) ≫ (ρ_ (cellW Y)).inv :=
    congrArg (_ ≫ ·) (cellActDv_eq_cap Y b)
  exact (congrArg₂ (fun A l => Chains.RightLeftComm A l) hT.symm e.symm).mp k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
