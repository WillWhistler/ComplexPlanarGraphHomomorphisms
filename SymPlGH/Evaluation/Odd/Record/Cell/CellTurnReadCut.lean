module

public import SymPlGH.Evaluation.Odd.Chains.PtReadTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegChartPins
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The turned action of a state on `Wᵛ` read at the pins (Lemma 15.17)

Lemma 15.17 (the turned action `κ = ρ c` of the host on `Sᵛ`), Lemma 15.17 (the right leg
acts on `Sᵛ` at the matching cut), Lemma 15.17.

At the cell, an actual state `y : 𝟙 → H` acts on `Wᵛ` through the right leg of an actual chart `χ : H → W Wᵛ` landing
in the cut, `ρ⁻¹ (Wᵛ ◁ y) (cellLegR χ)`. The right leg read at a pin is its cut reading, the leg ending in the position
of the cell on `Wᵛ`, read as the idempotent cut (`cellLegR_rd_eq_cutRAct`). The pin `t` passes `Wᵛ` to the pin `s`
where the state is read, with the block `B_(s t)`; the leg confines to the cut `Q_t = B_(t₀ t)`, which is orthogonal to
the other blocks of its column, so the state is read at the copied pair at every pin: the turned action reads at `t`
as `Q_t (Σ_a ŷ(t₀, a) X_a) Q_t` (`pairReadAll_turn_of_cut`), `X_a` the chart at the copied pair with its first letter
turned, and it is confined on the left to `Q_t` (`pin_mul_turnRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  SymPlGH.Evaluation.Odd.Record.Notation.CRY

/-- The cut past `Wᵛ` at the copied pair is idempotent. -/
theorem passCut_Wv_idem (t : oneSlotPt S) :
    (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t * (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t =
      (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t := by
  have hQ := (cellPtRead Y).passCut_eq_passageBlock (cellPtRead_pass_Wv_magic Y) (cellPairPt S) t
  rw [hQ]
  exact ((cellPtRead_pass_Wv_magic Y).idempotent _ _).eq

/-- **The right leg of a chart read at a pin is its cut reading**: the leg ends in the position of the cell on `Wᵛ`,
read as the idempotent cut. -/
theorem cellLegR_rd_eq_cutRAct {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (t : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) H))
    (y' y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    (cellPtRead Y).cutRAct (cellLegR Y χ) (cellPairPt S) (t, a) y' y =
      (cellPtRead Y).rd (cellLegR Y χ) (t, y') (t, (cellPtRead Y).pt (cellWv Y) H y a) := by
  have hk : ((cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ (cellCapWvW Y ▷ cellWv Y) ≫
      (λ_ (cellWv Y)).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerLeft_mem _ hχ) ((EActY).comp_mem
      (ChainData.associator_inv_actual (act := EActY) _ _ _) ((EActY).comp_mem
        ((EActY).whiskerRight_mem _ (cellCapWvW_actual Y)) ((EActY).leftUnitor_mem _)))
  have hl : cellLegR Y χ = ((cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫
      (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom) ≫ cellPosR Y := by
    rw [cellLegR_eq]
    simp only [Category.assoc]
  rw [hl]
  exact (cellPtRead Y).rd_eq_cutRAct_of_end hk (cellPosR_actual Y) (cellPairPt S) t (cellPtRead_rd_posR Y t)
    (passCut_Wv_idem Y t) a y' y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
