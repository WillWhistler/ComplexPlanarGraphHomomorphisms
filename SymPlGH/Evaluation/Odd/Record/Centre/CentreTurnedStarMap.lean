module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedUnit
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartPinStar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCupIntertwine
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarR
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLift
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLoop
public import SymPlGH.Evaluation.Odd.Chains.TurnedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The `*`-law of the turned action of the centre as maps of words (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word
by the host product), Lemma 15.17 (the centre projection of the host).

The chart of the twisted vacuum intertwines the cups (`hostChartU_cup`, from `cellVacChart_cup_intertwine`), so its
right leg has the `*`-law `ℓ† = ρ⁻¹ (Wᵛ ◁ c) α⁻¹ (ℓ ▷ H)` with the cup `c = η₀ m₀†` of the host
(`legU_adjoint`); the passage of the host through `Wᵛ` is unitary and natural for the leg, and the crossed cup
`c τ†` passes `Wᵛ` (the unit passes literally, `m₀` as the cable, `τ` the self-passage maps the cable to itself),
so the turned action has `hostTurn† = λ⁻¹ ((c τ†) ▷ Wᵛ) α (H ◁ hostTurn)` (`hostTurn_adjoint`). The centre
projection `e` is self-adjoint, natural for `τ` and a bimodule map over the centre, so the crossed cup cut by `e` on
one leg is cut on both (`crossCup_centre_cell`) and the turned action of the centre has the `*`-law with the cut cup
`c τ† (e ▷ H)` (`centreTurn_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY Notation.AWY Notation.Unit₀Y_2 Notation.dB

set_option hygiene false in
local notation "τY" => (BraidedY).hostDetector.pass (HostY).obj

set_option hygiene false in
local notation "cupY" => (Unit₀Y) ≫ (AWY).adjoint (Mul₀Y)

set_option maxHeartbeats 1600000 in
/-- **The chart of the twisted vacuum intertwines the cups** as maps of words: `Ω (W Wᵛ ◁ χ†) = η₀ m₀† (χ ▷ H)`. -/
theorem hostChartU_cup :
    cellNestAW Y ≫ ((cellW Y ⊗ cellWv Y) ◁ (AWY).adjoint (hostChartU Y)) =
      (cupY) ≫ (hostChartU Y ▷ (HostY).obj) := by
  apply InducedCategory.hom_ext; apply InducedCategory.hom_ext
  have h := Y.cellVacChart_cup_intertwine
  have e1 := cellNestAW_hom Y
  have e2 : (hostChartU Y).hom.hom = Y.cellVacChart := rfl
  exact ((congrArg₂ (fun a b => a ≫ (((WY) ⊗ BimCat.dualObj (WY)) ◁ (dB).adjoint b)) e1 e2).trans
    ((Category.assoc _ _ _).trans h)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun b => ((Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom) ≫
        (b ▷ _)) e2.symm))

set_option maxHeartbeats 800000 in
/-- **The chart of the twisted vacuum is fixed by the position on the right of `Wᵛ`.** -/
theorem hostChartU_posR : hostChartU Y ≫ (cellW Y ◁ cellPosR Y) = hostChartU Y := by
  have e : hostChartU Y = (ιP) ≫ Y.probeRealW ≫ Y.jHostChartW :=
    (hostChartU_eq Y).trans (congrArg ((ιP) ≫ ·) Y.jHostChartL_eq_comp)
  exact (congrArg (· ≫ (cellW Y ◁ cellPosR Y)) e).trans (((Category.assoc _ _ _).trans (congrArg ((ιP) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (Y.probeRealW ≫ ·) Y.jHostChartW_posR)))).trans e.symm)

/-- The right leg of the chart of the twisted vacuum absorbs the position. -/
theorem cellLegR_hostChartU : cellLegR Y (hostChartU Y) = (cellWv Y ◁ hostChartU Y) ≫
    (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ ((AWY).adjoint (cellCupW Y) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom :=
  Chains.leg_comp_of_fix (hostChartU Y) ((AWY).adjoint (cellCupW Y)) (cellPosR Y) (hostChartU_posR Y)

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the right leg of the chart of the twisted vacuum**: `ℓ† = ρ⁻¹ (Wᵛ ◁ η₀ m₀†) α⁻¹ (ℓ ▷ H)`. -/
theorem legU_adjoint : (AWY).adjoint (cellLegR Y (hostChartU Y)) = (ρ_ (cellWv Y)).inv ≫
    (cellWv Y ◁ (cupY)) ≫ (α_ (cellWv Y) (HostY).obj (HostY).obj).inv ≫ (cellLegR Y (hostChartU Y) ▷ (HostY).obj) := by
  have hsn : (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ (AWY).adjoint (cellCapW Y)) ≫
      (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ ((AWY).adjoint (cellCupW Y) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom =
        𝟙 (cellWv Y) := cellWv_snake Y
  have h := Chains.legR_adjoint_of_cup (AWY) (hostChartU Y) ((AWY).adjoint (cellCapW Y)) (cellCupW Y) (cupY) hsn
    (hostChartU_cup Y)
  have e := cellLegR_hostChartU Y
  exact (congrArg (AWY).adjoint e).trans (h.trans (congrArg (fun l => (ρ_ (cellWv Y)).inv ≫
    (cellWv Y ◁ (cupY)) ≫ (α_ (cellWv Y) (HostY).obj (HostY).obj).inv ≫ (l ▷ (HostY).obj)) e.symm))

set_option maxHeartbeats 1600000 in
/-- **The crossed cup of the host passes `Wᵛ`** as the cable of the host. -/
theorem crossCup_passes : (λ_ (cellWv Y)).inv ≫ (((cupY) ≫ (AWY).adjoint (τY)) ▷ cellWv Y) ≫
    DetectorPassage.cablePass (BraidedY).hostDetector (BraidedY).hostDetector (cellWv Y) =
    (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ ((cupY) ≫ (AWY).adjoint (τY))) :=
  DetectorPassage.cup_passes_cable (BraidedY).hostDetector (cellWv Y) (Unit₀Y) (Mul₀Y) (τY)
    (hostUnit₀_flip Y) (hostMul₀_mulFlip_Wv Y)
    (DetectorPassage.selfPass_flips_of_natural _ _ ((BraidedY).hostDetector_natural_pass (cellWv Y)))

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the turned action of the host**: `hostTurn† = λ⁻¹ ((c τ†) ▷ Wᵛ) α (H ◁ hostTurn)`. -/
theorem hostTurn_adjoint : (AWY).adjoint (hostTurn Y) = (λ_ (cellWv Y)).inv ≫
    (((cupY) ≫ (AWY).adjoint (τY)) ▷ cellWv Y) ≫ (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫
      ((HostY).obj ◁ hostTurn Y) :=
  Chains.turned_adjoint_of_leg (AWY) ((BraidedY).hostDetector.pass (cellWv Y))
    ((BraidedY).hostDetector.pass (cellWv Y ⊗ (HostY).obj)) (τY) (cellLegR Y (hostChartU Y)) (cupY)
    ((BraidedY).hostDetector.tensor _ _) ((BraidedY).hostDetector.unitary _) ((BraidedY).hostDetector.unitary' _)
    (hostPass_natural_legU Y) (legU_adjoint Y)
    (DetectorPassage.cablePass (BraidedY).hostDetector (BraidedY).hostDetector (cellWv Y)) rfl (crossCup_passes Y)

set_option maxHeartbeats 800000 in
/-- The centre projection of the host is the loop projection of its regular bimodule. -/
theorem centreY_e_eq : (HostY).regular.loopProj = (CentreY).e :=
  (show CentreNY = (HostY).regular.loopProj from rfl).symm.trans
    (cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).symm

set_option maxHeartbeats 1600000 in
/-- **The centre projection is a bimodule map over the centre**: `(H ◁ e) m e = (e ▷ H) (H ◁ e) m`. -/
theorem centreY_bimod : ((HostY).obj ◁ (CentreY).e) ≫ (HostY).mul ≫ (CentreY).e = ((CentreY).e ▷ (HostY).obj) ≫
    ((HostY).obj ◁ (CentreY).e) ≫ (HostY).mul := by
  have hfix : ((HostY).obj ◁ (HostY).regular.loopProj) ≫ (HostY).regular.left =
      ((HostY).obj ◁ (HostY).regular.loopProj) ≫ (HostY).regular.cross :=
    ((HostY).regular.comp_loopProj_eq_iff _).mp (HostY).regular.loopProj_idem
  exact (congrArg (fun e => ((HostY).obj ◁ e) ≫ (HostY).mul ≫ e = (e ▷ (HostY).obj) ≫ ((HostY).obj ◁ e) ≫
    (HostY).mul) (centreY_e_eq Y)).mp ((HostY).regular.left_loopProj_of_crossed _ hfix)

set_option maxHeartbeats 800000 in
/-- **The self-passage of the host is natural for its centre projection.** -/
theorem centreY_natural : ((HostY).obj ◁ (CentreY).e) ≫ τY = τY ≫ ((CentreY).e ▷ (HostY).obj) :=
  (congrArg (fun e => ((HostY).obj ◁ e) ≫ τY = τY ≫ (e ▷ (HostY).obj))
    (cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).symm).mp
    (cellCentre_natural_host Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

set_option maxHeartbeats 800000 in
/-- The unscaled unit of the host is fixed by the centre projection. -/
theorem centreY_unit : (Unit₀Y) ≫ (CentreY).e = Unit₀Y :=
  (congrArg (fun e => (Unit₀Y) ≫ e = Unit₀Y)
    (cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).symm).mp
    (cellLastCentreN_unit₀ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

set_option maxHeartbeats 800000 in
/-- The self-passage of the host is a self-adjoint involution. -/
theorem selfPass_adjoint_invol : (AWY).adjoint (τY) = τY ∧ τY ≫ τY = 𝟙 _ := by
  have hs : (HostY).self.map = τY :=
    cellLastHostN_self_map Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  exact ⟨(congrArg (AWY).adjoint hs.symm).trans ((HostY).self_adjoint.trans hs),
    (congrArg₂ (· ≫ ·) hs.symm hs.symm).trans (HostY).self_invol⟩

set_option maxHeartbeats 800000 in
/-- The scales of the two vacua multiply to an invertible scale. -/
theorem hostScale_inv : (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
    (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) = 1 := by
  have ht : 0 < ((VacY) true).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d true))
  have hf : 0 < ((VacY) false).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d false))
  calc (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
        (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s)
      = (RangeClosure.k ((VacY) true).s * RangeClosure.k' ((VacY) true).s) *
          (RangeClosure.k ((VacY) false).s * RangeClosure.k' ((VacY) false).s) := by ring
    _ = 1 := by rw [Detectors.Alpha.rangeClosure_k_mul_k' ht, Detectors.Alpha.rangeClosure_k_mul_k' hf, one_mul]

set_option maxHeartbeats 1600000 in
/-- **The crossed cup of the host cut by the centre projection on one leg is cut on both.** -/
theorem crossCup_centre_cell : ((cupY) ≫ (AWY).adjoint (τY)) ≫ ((CentreY).e ▷ (HostY).obj) ≫
    ((HostY).obj ◁ (CentreY).e) = ((cupY) ≫ (AWY).adjoint (τY)) ≫ ((CentreY).e ▷ (HostY).obj) :=
  Chains.crossCup_centre (AWY) (CentreY).e (τY) (Mul₀Y) (HostY).mul (Unit₀Y) _ _ (zWordCode Y).e_adj
    (selfPass_adjoint_invol Y).1 (selfPass_adjoint_invol Y).2 (centreY_natural Y)
    (cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (hostScale_inv Y) (centreY_bimod Y) (centreY_unit Y)

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the turned action of the centre**: `ℓ† = λ⁻¹ ((c τ† (e ▷ H)) ▷ Wᵛ) α (H ◁ ℓ)`. -/
theorem centreTurn_adjoint : (AWY).adjoint (centreTurn Y (CentreY).e) = (λ_ (cellWv Y)).inv ≫
    ((((cupY) ≫ (AWY).adjoint (τY)) ≫ ((CentreY).e ▷ (HostY).obj)) ▷ cellWv Y) ≫
      (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫ ((HostY).obj ◁ centreTurn Y (CentreY).e) :=
  Chains.cut_adjoint_of_turned (AWY) (CentreY).e (hostTurn Y) ((cupY) ≫ (AWY).adjoint (τY)) (zWordCode Y).e_adj
    (hostTurn_adjoint Y) (crossCup_centre_cell Y)

set_option maxHeartbeats 800000 in
/-- On the centre the crossed unscaled product of the host is the product, in the spelling of the loop projection. -/
theorem centre_selfPass_mul₀_loop : ((HostY).regular.loopProj ⊗ₘ (HostY).regular.loopProj) ≫ τY ≫ (Mul₀Y) =
    ((HostY).regular.loopProj ⊗ₘ (HostY).regular.loopProj) ≫ (Mul₀Y) :=
  (congrArg (fun e => (e ⊗ₘ e) ≫ τY ≫ (Mul₀Y) = (e ⊗ₘ e) ≫ (Mul₀Y))
    (show CentreNY = (HostY).regular.loopProj from rfl)).mp (centre_selfPass_mul₀ Y)

set_option maxHeartbeats 800000 in
/-- The loop projection of the host is self-adjoint. -/
theorem loopProj_adjoint : (AWY).adjoint (HostY).regular.loopProj = (HostY).regular.loopProj :=
  (congrArg (AWY).adjoint (centreY_e_eq Y)).trans ((zWordCode Y).e_adj.trans (centreY_e_eq Y).symm)

set_option maxHeartbeats 800000 in
/-- The unscaled unit of the host is fixed by the loop projection. -/
theorem unit_loopProj : (Unit₀Y) ≫ (HostY).regular.loopProj = Unit₀Y :=
  (congrArg ((Unit₀Y) ≫ ·) (centreY_e_eq Y)).trans (centreY_unit Y)

set_option maxHeartbeats 800000 in
/-- The crossed cup cut by the loop projection on one leg is cut on both. -/
theorem crossCup_loop : ((cupY) ≫ (AWY).adjoint (τY)) ≫ ((HostY).regular.loopProj ▷ (HostY).obj) ≫
    ((HostY).obj ◁ (HostY).regular.loopProj) = ((cupY) ≫ (AWY).adjoint (τY)) ≫
      ((HostY).regular.loopProj ▷ (HostY).obj) :=
  (congrArg (fun e => ((cupY) ≫ (AWY).adjoint (τY)) ≫ (e ▷ (HostY).obj) ≫ ((HostY).obj ◁ e)) (centreY_e_eq Y)).trans
    ((crossCup_centre_cell Y).trans
      (congrArg (fun e => ((cupY) ≫ (AWY).adjoint (τY)) ≫ (e ▷ (HostY).obj)) (centreY_e_eq Y)).symm)

set_option maxHeartbeats 800000 in
/-- **The cut crossed cup is the cup of the code of the centre** (loop projection spelling). -/
theorem cupZ_eq_loop : ((cupY) ≫ (AWY).adjoint (τY)) ≫ ((HostY).regular.loopProj ▷ (HostY).obj) =
    (Unit₀Y) ≫ (AWY).adjoint ((HostY).centreMul₀ (Mul₀Y)) :=
  Chains.cutCup_eq (AWY) (HostY).regular.loopProj (τY) (Mul₀Y) (Unit₀Y) (loopProj_adjoint Y)
    (centre_selfPass_mul₀_loop Y) (unit_loopProj Y) (crossCup_loop Y)

set_option maxHeartbeats 800000 in
/-- **The cut crossed cup is the cup of the code of the centre**: `c τ† (e ▷ H) = η₀ ((e ⊗ e) m₀ e)†`. -/
theorem cupZ_eq : ((cupY) ≫ (AWY).adjoint (τY)) ≫ ((CentreY).e ▷ (HostY).obj) =
    (Unit₀Y) ≫ (AWY).adjoint ((HostY).centreMul₀ (Mul₀Y)) :=
  (congrArg (fun e => ((cupY) ≫ (AWY).adjoint (τY)) ≫ (e ▷ (HostY).obj)) (centreY_e_eq Y)).symm.trans (cupZ_eq_loop Y)

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the turned action of the centre with the cup of the code of the centre**:
`ℓ† = λ⁻¹ ((η₀ ((e ⊗ e) m₀ e)†) ▷ Wᵛ) α (H ◁ ℓ)`. -/
theorem centreTurn_adjoint_code : (AWY).adjoint (centreTurn Y (CentreY).e) = (λ_ (cellWv Y)).inv ≫
    (((Unit₀Y) ≫ (AWY).adjoint ((HostY).centreMul₀ (Mul₀Y))) ▷ cellWv Y) ≫
      (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫ ((HostY).obj ◁ centreTurn Y (CentreY).e) := by
  exact (centreTurn_adjoint Y).trans (congrArg (fun c => (λ_ (cellWv Y)).inv ≫ (c ▷ cellWv Y) ≫
    (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫ ((HostY).obj ◁ centreTurn Y (CentreY).e)) (cupZ_eq Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
