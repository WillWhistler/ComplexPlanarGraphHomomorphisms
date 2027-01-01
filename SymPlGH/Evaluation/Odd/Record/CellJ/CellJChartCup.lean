module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartCupMirror
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartUnit
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealize
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWSplit
public import SymPlGH.Decision.Spaces.Pair.ChartCupMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the pad intertwines the Frobenius cups on both legs
# (Lemmas 15.17 and 15.16)

Lemma 15.17, Section 15 (`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`), Lemma 15.16.

At the cell, `φ = χ_C ι` is the chart `χ_C` of the host letters `C = Q P` on the pad followed by the inclusion `ι` of
the pad into `W Wᵛ`, `μ_C` the twisted product of the host letters and `η_C` the product of the units of the probes:

* `jHostPad_comp_adj`, `jHostPad_fixed`: `φ φ† = e`, the position of the cell acting on `C`, which fixes `φ`;
* `jHostPad_range`: **the range `φ† φ` is the two-sided cut `e·e` of `W Wᵛ`** (the chart of the fine host is onto
  the pad); `jHostPad_cupInvariant`, `jHostPad_cupInvariantL`: so it is invariant for the cup of `W.dualEnd s` on
  either leg;
* `jHostPad_unit`, `jHostPad_elemRMul_range`: `η_C φ` is the unit of `W.dualEnd s` cut by the position, and right
  multiplication by it fixes the range;
* `jHostPad_cup_intertwine`: **`u (W.dualEnd s).mul† (W Wᵛ ◁ φ†) = η_C μ_C† (φ ▷ C)`**;
* `jHostPad_cup_intertwine_mirror`: **`u (W.dualEnd s).mul† (φ† ▷ W Wᵛ) = η_C μ_C† (C ◁ φ)`**. The two laws together
  say that the cup `η_C μ_C†` is symmetric against the cup of `W Wᵛ`, which Lemma 15.17 proves for the cup of a
  special Frobenius algebra whose unit has squared norm its dimension.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Layers

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] (d : MonoidalDagger 𝒞)

/-- **The conjugate of an isometry followed by a map**: `(i^* j)^* (i^* j) = j^* j` for `i i^* = 1`. -/
theorem adj_conj_comp_of_iso {B X R : 𝒞} (i : B ⟶ X) (j : B ⟶ R) (hi : i ≫ d.adjoint i = 𝟙 B) :
    d.adjoint (d.adjoint i ≫ j) ≫ (d.adjoint i ≫ j) = d.adjoint j ≫ j := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc i, hi, Category.id_comp]

/-- **The range of a chart through a layer with initial projection a central action and a coisometric layer**:
`(a b c)^* (a b c) = c^* c` when `a^* a = z`, `b^* b = 1` and `z` fixes the range `c^* c`. -/
theorem range_of_layers {P Q S A : 𝒞} (a : P ⟶ Q) (b : Q ⟶ S) (c : S ⟶ A) (z : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞)
    (ha : d.adjoint a ≫ a = unitLeft z Q) (hb : d.adjoint b ≫ b = 𝟙 S) (R : A ⟶ A) (hc : d.adjoint c ≫ c = R)
    (hz : R ≫ unitLeft z A = R) :
    d.adjoint (a ≫ b ≫ c) ≫ (a ≫ b ≫ c) = R := by
  have e1 : d.adjoint (a ≫ b ≫ c) ≫ (a ≫ b ≫ c) =
      d.adjoint c ≫ d.adjoint b ≫ (d.adjoint a ≫ a) ≫ b ≫ c := by
    simp only [d.adjoint_comp, Category.assoc]
  rw [e1, ha]
  calc d.adjoint c ≫ d.adjoint b ≫ unitLeft z Q ≫ b ≫ c = d.adjoint c ≫ d.adjoint b ≫ (b ≫ c) ≫ unitLeft z A := by
        rw [unitLeft_natural]
    _ = (d.adjoint c ≫ (d.adjoint b ≫ b) ≫ c) ≫ unitLeft z A := by simp only [Category.assoc]
    _ = R ≫ unitLeft z A := by rw [hb, Category.id_comp, hc]
    _ = R := hz

/-- **Right multiplication by an element cut on both sides by an idempotent endomorphism of the unit** is the
right action of the endomorphism followed by right multiplication by the element. -/
theorem elemRMul_unit_cut {A : 𝒞} (N : A ⊗ A ⟶ A) (V : 𝟙_ 𝒞 ⟶ A) {z : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞} (hz : z ≫ z = z)
    (hV1 : (ρ_ A).inv ≫ (A ◁ V) ≫ N = 𝟙 A) :
    elemRMul N (V ≫ lact z A ≫ ract z A) = ract z A := by
  have hV : V ≫ lact z A ≫ ract z A = z ≫ V := by
    rw [← Category.assoc, comp_lact_of_unit, Category.assoc, comp_ract_of_unit, ← Category.assoc, hz]
  rw [hV]
  unfold elemRMul
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.comp_id (ract z A), ← hV1]
  simp only [ract, Category.assoc, Iso.hom_inv_id_assoc]

/-- A self-adjoint action fixing a map from the right fixes its adjoint from the left. -/
theorem comp_adjoint_of_fix {X Y : 𝒞} (φ : X ⟶ Y) (r : Y ⟶ Y) (hr : d.adjoint r = r) (h : φ ≫ r = φ) :
    r ≫ d.adjoint φ = d.adjoint φ := by
  have h' := congrArg d.adjoint h
  rwa [d.adjoint_comp, hr] at h'

end Layers

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.sY Notation.dB Notation.IncCY
  Notation.VacEY_FHY_etc Notation.cupWY_padEY_etc Notation.U₀Y

set_option hygiene false in
local notation "AY" => (WY) ⊗ BimCat.dualObj (WY)

set_option maxHeartbeats 2000000 in
/-- **The corners and the splittings of the probes conjugate to the position of the cell on the fine host**:
`K^* K = e` for `K = (i_B ⊗ i_A)^* (j_R ⊗ j_L)`. -/
theorem cellJK_adj_comp : (dB).adjoint (KY) ≫ (KY) = unitLeft (posY) (FHY) := by
  have hpos := Y.M.leftPosS_comp_rightPosS Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)
  have he₀ : (e₀Y) ≫ (e₀Y) = (e₀Y) := hpos.symm ▸ Y.posY_idem
  have hrR := Y.M.cellSplitCalARight_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hrL := Y.M.cellSplitCalALeft_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hi : ((JCY).iB ⊗ₘ (JCY).iA) ≫ BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) = 𝟙 _ :=
    (congrArg (fun t => ((JCY).iB ⊗ₘ (JCY).iA) ≫ t) (BimCat.adj_tensorHom_bim _ _)).trans
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg₂ (fun a b => a ⊗ₘ b) (JCY).iB_iso (JCY).iA_iso).trans (MonoidalCategory.id_tensorHom_id _ _)))
  have hj : BimCat.adj ((SplRY).j ⊗ₘ (SplLY).j) ≫ ((SplRY).j ⊗ₘ (SplLY).j) =
      unitLeft (e₀Y) _ ⊗ₘ unitLeft (e₀Y) _ :=
    (congrArg (fun t => t ≫ ((SplRY).j ⊗ₘ (SplLY).j)) (BimCat.adj_tensorHom_bim _ _)).trans
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun a b => a ⊗ₘ b) hrR hrL))
  have hcR := Y.M.posCommutes_calA_right Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR)
  have ht := unitLeft_tensorHom_of_commutes (Y := FO Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL
    (cpass_whole Y.O.res Y.M.DL)) he₀ hcR
  have hu : unitLeft (e₀Y) (FHY) = unitLeft (posY) (FHY) := congrArg (fun z => unitLeft z (FHY)) hpos
  exact ((adj_conj_comp_of_iso (dB) ((JCY).iB ⊗ₘ (JCY).iA) ((SplRY).j ⊗ₘ (SplLY).j) hi).trans hj).trans
    (ht.trans hu)

/-- **The initial projection of the chart of the host letters on the pad is the position of the cell**:
`φ φ† = e`. -/
theorem jHostPad_comp_adj : (Y.jHostChart ≫ (padIncl)) ≫ (dB).adjoint (Y.jHostChart ≫ (padIncl)) =
    unitLeft (posY) _ :=
  (Chains.BimCat.comp_iso_comp_adj _ _ (BimCat.cutPairIncl_iso _ _ _ _ _)).trans Y.jHostChart_comp_adj

/-- **The position of the cell fixes the chart of the host letters on the pad.** -/
theorem jHostPad_fixed : unitLeft (posY) _ ≫ (Y.jHostChart ≫ (padIncl)) = Y.jHostChart ≫ (padIncl) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (padIncl)) Y.jHostChart_fixed)

set_option maxHeartbeats 2000000 in
/-- **The range of the chart of the host letters on the pad is the two-sided cut of `W Wᵛ` by the position.** -/
theorem jHostPad_range : (dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl)) =
    lact (posY) (AY) ≫ ract (posY) (AY) := by
  have hrι := BimCat.cutPairIncl_range (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  have hχco := Y.M.cellPadChart_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hK := Y.cellJK_adj_comp
  have hl : (lact (posY) (AY) ≫ ract (posY) (AY)) ≫ unitLeft (posY) (AY) = lact (posY) (AY) ≫ ract (posY) (AY) := by
    have h1 : unitLeft (posY) (AY) = lact (posY) (AY) := rfl
    rw [h1, Category.assoc, ← lact_ract, ← Category.assoc, lact_comp, Y.posY_idem]
  have e : Y.jHostChart ≫ (padIncl) = (KY) ≫ (chiY) ≫ (padIncl) :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) ≫ t)
      (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
  have L := range_of_layers (dB) (KY) (chiY) (padIncl) (posY) hK hχco _ hrι hl
  exact (congrArg (fun ψ => (dB).adjoint ψ ≫ ψ) e).trans L

set_option maxHeartbeats 2000000 in
/-- **The range of the chart of the host letters on the pad is invariant for the cup of `W.dualEnd s`.** -/
theorem jHostPad_cupInvariant :
    CupInvariant (cupWY) ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl))) := by
  exact (congrArg (CupInvariant (cupWY)) Y.jHostPad_range).mpr (cupInvariant_lact_ract Y.posY_idem (cupWY))

set_option maxHeartbeats 2000000 in
/-- **The range of the chart of the host letters on the pad is invariant on the first leg for the cup of
`W.dualEnd s`.** -/
theorem jHostPad_cupInvariantL :
    CupInvariantL (cupWY) ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl))) := by
  exact (congrArg (CupInvariantL (cupWY)) Y.jHostPad_range).mpr (cupInvariantL_lact_ract Y.posY_idem (cupWY))

set_option maxHeartbeats 2000000 in
/-- **The chart of the host letters on the pad carries the product of the units of the probes to the unit of
`W.dualEnd s` cut by the position on both sides.** -/
theorem jHostPad_unit : (U₀Y) ≫ (Y.jHostChart ≫ (padIncl)) =
    (BimCat.dualEnd (WY) (sY)).unit ≫ lact (posY) (AY) ≫ ract (posY) (AY) := by
  have h := cellJHostChart_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  exact (Linear.smul_comp _ _ _ _ _ _).symm

set_option maxHeartbeats 2000000 in
set_option linter.style.haveILetI false in
/-- **Right multiplication by the image of the unit fixes the range of the chart on the pad**:
`R_(η_C φ) φ† φ = φ† φ`. -/
theorem jHostPad_elemRMul_range :
    letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
      (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
    elemRMul (BimCat.dualEnd (WY) (sY)).mul ((U₀Y) ≫ (Y.jHostChart ≫ (padIncl))) ≫
        ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl))) =
      (dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl)) := by
  letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
  have hR := elemRMul_unit_cut (BimCat.dualEnd (WY) (sY)).mul (BimCat.dualEnd (WY) (sY)).unit Y.posY_idem
    (pairMidProd_mul_unit (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md)
  have hpr : (Y.jHostChart ≫ (padIncl)) ≫ ract (posY) (AY) = Y.jHostChart ≫ (padIncl) :=
    (Category.assoc _ _ _).trans (congrArg (Y.jHostChart ≫ ·) (Y.padIncl_ract))
  have hra : (dB).adjoint (ract (posY) (AY)) = ract (posY) (AY) :=
    CornerCross.adjoint_ract (d := dB) (posY)
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) _
  have hpa := comp_adjoint_of_fix (dB) (Y.jHostChart ≫ (padIncl)) (ract (posY) (AY)) hra hpr
  calc elemRMul (BimCat.dualEnd (WY) (sY)).mul ((U₀Y) ≫ (Y.jHostChart ≫ (padIncl))) ≫
        ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl)))
      = ract (posY) (AY) ≫ ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ≫ (Y.jHostChart ≫ (padIncl))) :=
        congrArg (· ≫ _) ((congrArg (elemRMul (BimCat.dualEnd (WY) (sY)).mul) Y.jHostPad_unit).trans hR)
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (Y.jHostChart ≫ (padIncl))) hpa)

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- **The chart of the host letters on the pad intertwines the Frobenius cups** (Lemma 15.17):
`u (W.dualEnd s).mul† (W Wᵛ ◁ φ†) = η_C μ_C† (φ ▷ C)`. -/
theorem jHostPad_cup_intertwine :
    (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul ≫
        (_ ◁ (dB).adjoint (Y.jHostChart ≫ (padIncl))) =
      (U₀Y) ≫ (dB).adjoint (MuCY).hom ≫ ((Y.jHostChart ≫ (padIncl)) ▷ _) := by
  letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
  have hcup := Y.jHostPad_cupInvariant
  have hmul := Y.jHostChartPad_mul
  have hiso := Y.jHostPad_comp_adj
  have hfix := Y.jHostPad_fixed
  have hE'a : ∀ X, (dB).adjoint (unitLeft (posY) X) = unitLeft (posY) X := fun X =>
    (unitLeft_adjoint (d := dB) _ X).trans (congrArg (fun z => unitLeft z _)
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))))
  have hQ : UnitCommutes (JCY).e.hom _ := congrArg InducedCategory.Hom.hom (JCY).e_Q
  have hP : UnitCommutes (JCY).e.hom _ := congrArg InducedCategory.Hom.hom (JCY).e_P
  have hco := (congrArg (fun z => UnitCommutes z _) Y.jCorner_e_hom).mp (unitCommutes_tensor_bim hQ hP)
  have hL := unitLeft_whiskerRight_mul (posY) (MuCY).hom
  have hR := whiskerLeft_unitLeft_mul hco (MuCY).hom
  have hfA' := pairMidProd_frobenius_left (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have humA := pairMidProd_unit_mul (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have hRP := Y.jHostPad_elemRMul_range
  exact chart_cup_intertwine_right (dB) hmul hiso hfix (hE'a _) hL hR rfl
    ((Category.assoc _ _ _).symm.trans (hcup.trans (Category.assoc _ _ _))) hfA' humA (Category.id_comp _) hRP

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- **The chart of the host letters on the pad intertwines the Frobenius cups on the other leg**
(Lemma 15.17): `u (W.dualEnd s).mul† (φ† ▷ W Wᵛ) = η_C μ_C† (C ◁ φ)`. With `jHostPad_cup_intertwine` this is the
symmetry of the cup `η_C μ_C†` against the cup of `W Wᵛ` on the range of `φ`, which Lemma 15.17 proves for the cup
of a special Frobenius algebra whose unit has squared norm its dimension. -/
theorem jHostPad_cup_intertwine_mirror :
    (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul ≫
        ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ▷ _) =
      (U₀Y) ≫ (dB).adjoint (MuCY).hom ≫ (_ ◁ (Y.jHostChart ≫ (padIncl))) := by
  letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
  have hcup := Y.jHostPad_cupInvariantL
  have hmul := Y.jHostChartPad_mul
  have hiso := Y.jHostPad_comp_adj
  have hfix := Y.jHostPad_fixed
  have hE'a : ∀ X, (dB).adjoint (unitLeft (posY) X) = unitLeft (posY) X := fun X =>
    (unitLeft_adjoint (d := dB) _ X).trans (congrArg (fun z => unitLeft z _)
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))))
  have hQ : UnitCommutes (JCY).e.hom _ := congrArg InducedCategory.Hom.hom (JCY).e_Q
  have hP : UnitCommutes (JCY).e.hom _ := congrArg InducedCategory.Hom.hom (JCY).e_P
  have hco := (congrArg (fun z => UnitCommutes z _) Y.jCorner_e_hom).mp (unitCommutes_tensor_bim hQ hP)
  have hL := unitLeft_whiskerRight_mul (posY) (MuCY).hom
  have hR := whiskerLeft_unitLeft_mul hco (MuCY).hom
  have hfA' := pairMidProd_frobenius_left (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have humA := pairMidProd_unit_mul (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have hRP := Y.jHostPad_elemRMul_range
  exact chart_cup_intertwine_mirror (dB) hmul hiso hfix (hE'a _) hL hR rfl
    ((Category.assoc _ _ _).symm.trans (hcup.trans (Category.assoc _ _ _))) hfA' humA (Category.id_comp _) hRP

end RNatCell

end SymPlGH.Evaluation.Odd.Record
