module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostSquare
public import SymPlGH.Evaluation.Odd.Chains.CapActCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSideHostTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDvNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPhiCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseCharts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# CellHostCableLeg

The single-wire cable on the whole host (Lemma 15.17, the turned action on the second wire): the host passage of the
single dual letter followed by the side action is the scaled host chart leg,
p ; cellSideLU = (t ⊗ 1) ; (1_F ⊗ a_T) ; a_F = c_S cellLegLW(hostChartU) (`cellSideLU_after_cable`,
`cellSideLU_cable_leg`), and the same holds for the host cable of the whole host (`single_host_cable_leg`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace Chains
/-- Replacing a factor of the left side. -/
theorem sideL_replace {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {T F W : C} (tf : T ⊗ F ⟶ F ⊗ T) (at₁ at₂ : T ⊗ W ⟶ W) (af₁ af₂ : F ⊗ W ⟶ W)
    (g₁ g₂ : (T ⊗ F) ⊗ W ⟶ W) (c : ℂ)
    (ht : at₁ = at₂) (hf : af₁ = af₂) (hg : g₁ = g₂)
    (h : (tf ▷ W) ≫ (α_ F T W).hom ≫ (F ◁ at₂) ≫ af₂ = c • g₂) :
    (tf ▷ W) ≫ (α_ F T W).hom ≫ (F ◁ at₁) ≫ af₁ = c • g₁ := by
  rw [ht, hf, hg, h]

/-- If the cable is an identity whiskered by `W` followed by `p`, then the cable followed by `g` is
    `p` followed by `g`. -/
theorem cable_of_id {C : Type*} [Category C] [MonoidalCategory C] {H W : C}
    (cab p : H ⊗ W ⟶ W ⊗ H) (g : W ⊗ H ⟶ W)
    (h : cab = (𝟙 H ▷ W) ≫ p) : cab ≫ g = p ≫ g := by
  rw [h, id_whiskerRight, Category.id_comp]
end Chains

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN Notation.BraidedY Notation.κY Notation.mulY
  Notation.Mul₀Y_3 Notation.ιP Notation.MP


set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-- The left side after the cable of the host. -/
theorem cellSideLU_after_cable (hcup : cupWire Y ∈ (EActY).actual) :
    (BraidedY).hostDetector.pass (wireListWord Y [false]) ≫ cellSideLU Y =
      ((StrandY true).pass (blockWord Y false) ▷ wireListWord Y [false]) ≫
        (α_ (blockWord Y false) (blockWord Y true) (wireListWord Y [false])).hom ≫
          (blockWord Y false ◁ cellActDv Y true) ≫ cellActDv Y false := by
  have htf : (StrandY true).pass (blockWord Y false) ≫ (κY) = 𝟙 _ :=
    (congrArg (· ≫ (κY)) (cellStrand_true_false_adjoint Y)).trans (BraidedY).twist.unitary
  kernel_exact Chains.cable_sideL (blockPassMap Y true false)
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (blockPassMap Y true false))
    (blockPassMap Y false false)
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (blockPassMap Y false false))
    ((StrandY true).pass (blockWord Y false)) (κY)
    ((StrandY false).pass (blockWord Y true ⊗ wireListWord Y [false])) (cellActDv Y true) (cellActDv Y false)
    ((StrandY true).unitary' _) ((StrandY false).unitary' _) htf
    ((PassY).tensor false (blockWord Y true) (wireListWord Y [false]))
    (strand_natural_cellActDv Y false true hcup)

/-- The passage of the host through the wire followed by the left side is `cS` times the left leg
    of the host chart. -/
theorem cellSideLU_cable_leg (hcup : cupWire Y ∈ (EActY).actual) :
    (BraidedY).hostDetector.pass (wireListWord Y [false]) ≫ cellSideLU Y =
      (cSY) • Y.cellLegLW (hostChartU Y) := by
  refine (Y.cellSideLU_after_cable hcup).trans ?_
  kernel_exact Chains.sideL_replace ((StrandY true).pass (blockWord Y false))
    (cellActDv Y true) _ (cellActDv Y false) _ (Y.cellLegLW (hostChartU Y)) _ (cSY)
    (cellActDv_eq_cap Y true) (cellActDv_eq_cap Y false)
    (cellLegLW_eq_cap Y (hostChartU Y) (hostChartU_lact Y))
    (Chains.sideL_cap ((StrandY true).pass (blockWord Y false)) (cellChartCore Y false)
      (cellChartCore Y true) (cellCapWvW Y) (hostChartU Y) (cSY) (chartCore_pair_eq Y))

/-- The cable of the host through a single letter, followed by the left side, is `cS` times the
    left leg of the host chart. -/
theorem single_host_cable_leg (hcup : cupWire Y ∈ (EActY).actual) :
    hostCable Y (hostLetterPassesWhole Y) [false] ≫ cellSideLU Y =
      (cSY) • Y.cellLegLW (hostChartU Y) := by
  have h := treeHostCab_eq_detector Y (BraidedY).hostDetector (hostLetterPassesWhole Y) (Category.id_comp _)
    (hostLetterPassesWhole_map Y) (WireTree.ofList [false])
  kernel_exact (Chains.cable_of_id _ _ (cellSideLU Y) h).trans (Y.cellSideLU_cable_leg hcup)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
