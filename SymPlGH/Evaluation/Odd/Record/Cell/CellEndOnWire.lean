module

public import SymPlGH.Evaluation.Odd.Chains.PassCloseLeg
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassLegFull
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegFullAdjoint
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The closure of the scaled turned centre through the full right leg at the cell (Section 15)

Lemma 15.17 (the closure of the passed centre), Lemma 15.17 (the right legs act on
`Wᵛ`).

The inclusion of the host with the centre projection and a scale `κ` (`cutHostInclusion`) factors the scaled turned
centre as the passage followed by the full right leg (`turn_as_full`, from the passage of the centre projection
`pass_eZ_full`); the closure of the scaled turned centre against the full right leg and its adjoint is the right action
of the closed leg `endOnWire Y κ` (`turn_endOnWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 580000
set_option maxRecDepth 8000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.BraidedY Notation.ιP Notation.H_pV_etc

/-- Factoring a passed leg. -/
theorem factor_passed_leg {𝒞 : Type} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {U B X : 𝒞}
    (e : B ⟶ B) (p : B ⊗ U ⟶ U ⊗ B) (j : B ⟶ X) (r : U ⊗ X ⟶ U) (b : U ⊗ B ⟶ U)
    (hp : (e ▷ U) ≫ p = p ≫ (U ◁ e)) (hb : b = (U ◁ j) ≫ r) (κ : ℂ) :
    κ • ((e ▷ U) ≫ p ≫ b) = p ≫ (U ◁ (κ • (e ≫ j))) ≫ r := by
  rw [← Category.assoc, hp, hb, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    whiskerLeft_comp, Category.assoc, Category.assoc]

/-- The passage of the full right leg commutes with `eZ`. -/
theorem pass_eZ_full : ((eZ) ▷ cellWv Y) ≫ (pV) = (pV) ≫ (cellWv Y ◁ (eZ)) := by
  exact InducedCategory.hom_ext (centrePass_natE Y true)

/-- The cut inclusion of the host at the cell, scaled by `κ`. -/
def cutHostInclusion (κ : ℂ) := κ • ((eZ) ≫ (ιP) ≫ Y.probeRealW)

/-- The turned centre scaled by `κ` is the passage, then the cut host inclusion scaled by `κ`, then
    the right leg of the host chart. -/
theorem turn_as_full (κ : ℂ) :
    κ • centreTurn Y (eZ) = (pV) ≫ (cellWv Y ◁ cutHostInclusion Y κ) ≫ cellLegR Y Y.jHostChartW := by
  have eq : hostChartU Y = (ιP) ≫ Y.probeRealW ≫ Y.jHostChartW :=
    (hostChartU_eq Y).trans (congrArg ((ιP) ≫ ·) Y.jHostChartL_eq_comp)
  have hb : cellLegR Y (hostChartU Y) =
      (cellWv Y ◁ ((ιP) ≫ Y.probeRealW)) ≫ cellLegR Y Y.jHostChartW :=
    (congrArg (cellLegR Y) (eq.trans (Category.assoc _ _ _).symm)).trans
      (cellLegR_comp ((ιP) ≫ Y.probeRealW) Y.jHostChartW)
  exact factor_passed_leg (eZ) (pV) ((ιP) ≫ Y.probeRealW) (cellLegR Y Y.jHostChartW)
    (cellLegR Y (hostChartU Y)) (Y.pass_eZ_full) hb κ

/-- The end map on the wire at the cell, scaled by `κ`. -/
def endOnWire (κ : ℂ) : (H) ⟶ (H) :=
  closeLeg Y.jHostMulW (Y.cellJCupW ≫ ((H) ◁ (AWY).adjoint (cutHostInclusion Y κ)))
    ((pH) ≫ ((H) ◁ cutHostInclusion Y κ) ≫ Y.jHostMulW)

/-- The closure of the scaled turned centre through the full right leg is the end map on the wire. -/
theorem turn_endOnWire (κ : ℂ) :
    ((AWY).adjoint (κ • centreTurn Y (eZ)) ▷ (H)) ≫
      (α_ (BraidedY).hostDetector.obj (cellWv Y) (H)).hom ≫
      ((BraidedY).hostDetector.obj ◁ cellLegR Y Y.jHostChartW) ≫ (κ • centreTurn Y (eZ)) =
      (cellWv Y ◁ endOnWire Y κ) ≫ cellLegR Y Y.jHostChartW :=
  pass_closeLeg_adj _ _ (AWY) (cellLegR_jHostChartW_mul Y) (pV) (pH)
    ((BraidedY).hostDetector.pass (cellWv Y ⊗ (H))) ((BraidedY).hostDetector.tensor _ _)
    (hostPass_natural_legFull Y) ((BraidedY).hostDetector.unitary _) (cutHostInclusion Y κ)
    Y.cellJCupW (Y.legFull_adjoint) _ (turn_as_full Y κ)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
