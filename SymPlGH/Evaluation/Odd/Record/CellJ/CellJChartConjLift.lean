module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjZCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCentreRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompUnitCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeUnitConj
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftAnchorHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters is carried by the lifts with its slot-conjugate class (Section 15)

Section 15 (for a product feed the two units and take their nonzero output as the
anchor), Lemma 15.16 (the anchor rule at the position of the cut), Lemma 15.16 (the chart carries the
unit), Lemma 15.17.

At the cell of a support pair, for the chart `χ` of the host letters on the pad followed by the inclusion of the pad
into `W Wᵛ` (`jHostChartL`), with the anchor `ι = η_R ⊗ η_L ↦ ι χ`:

* `rincl_letterPair`: the realization of the word `W Wᵛ` of two letters is the coherence `W ◁ ρ⁻¹`;
* `jPadCut`, `jPadCut_actual`, `jPadCut_idem`: the cut of `W Wᵛ` by the position of the cell on both sides;
* `hostAnchor_hom`, `cutState_hostAnchor`: **the target anchor `ι χ` is a multiple of the coevaluation of `W` cut by
  the position on both sides**, a state passed literally by the lifts followed by an actual idempotent;
* `hostAnchor_gram`: its Gram is a nonzero multiple of the position of the cell;
* `realize_jHostChartL_ract`: the realization of `χ` absorbs the position on the right;
* `conjLift_jHostChartL`: **the realization of `χ` and its slot-conjugate class are natural for the lifts**;
* `cutSquare_jHostChart`: **the realization of `χ` forms a square with the cut crossing of every realized code with
  its bridge** — the premise `sq` of `cable_natural_of_cutSquare` at the chart.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **The realization of the word `W Wᵛ` of two letters is the coherence `W ◁ ρ⁻¹`.** -/
theorem rincl_letterPair :
    (liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.of (Sum.inl false) ⊗
      FreeMonoidalCategory.of (Sum.inl true)) = D.letter false ◁ (ρ_ (D.letter true)).inv := by
  change ((ρ_ (D.letter false)).inv ⊗ₘ (ρ_ (D.letter true)).inv) ≫ (α_ (D.letter false) (𝟙_ C) _).hom ≫
      (D.letter false ◁ (λ_ _).hom) = _
  monoidal

/-- The realization of the word `Wᵛ W Wᵛ W` is the identity. -/
theorem rincl_wire_four :
    (liftAlphabet real ru X hru fix).rincl (wire (lobj X) [true, false, true, false]) = 𝟙 _ :=
  (rincl_wire real ru X hru fix _).trans (eqToHom_refl _ _)

/-- The right action of an actual closed arrow is actual. -/
theorem ract_mem_of {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ∈ act.actual) (Z : C) : ract e Z ∈ act.actual := by
  have hr : (ρ_ Z).inv ∈ act.actual := by
    have := act.adjoint_mem (act.rightUnitor_mem Z); rwa [d.adjoint_rightUnitor] at this
  exact act.comp_mem hr (act.comp_mem (act.whiskerLeft_mem Z he) (act.rightUnitor_mem Z))

/-- The realization of a state of a word is the state followed by the realization of the word. -/
theorem realize_state {L : Type} (A : Detectors.Alpha.Realized D L) {V : FreeMonoidalCategory L}
    (g : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj V) :
    A.realize g = g ≫ A.rincl V := by
  change d.adjoint (𝟙 _) ≫ g ≫ A.rincl V = _
  rw [d.adjoint_id, Category.id_comp]

/-- The realization of a closed arrow is the arrow. -/
theorem realize_closed {L : Type} (A : Detectors.Alpha.Realized D L)
    (g : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶
      Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit) :
    A.realize g = g := by
  change d.adjoint (𝟙 _) ≫ g ≫ 𝟙 _ = g
  rw [d.adjoint_id, Category.id_comp, Category.comp_id]

/-- The realization of a map absorbing the right action of a closed arrow absorbs it. -/
theorem realize_ract_of_ract {L : Type} (A : Detectors.Alpha.Realized D L) {U V : FreeMonoidalCategory L}
    (g : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj V) (z : 𝟙_ C ⟶ 𝟙_ C)
    (h : g ≫ ract z (Detectors.Alpha.aread A.obj V) = g) :
    A.realize g ≫ ract z (D.wordObj (A.rword V)) = A.realize g := by
  unfold Detectors.Alpha.Realized.realize
  simp only [Category.assoc]
  rw [← ract_natural, ← Category.assoc g, h]

/-- **The two-sided cut of a coevaluation commutes with the inclusion `W ◁ ρ⁻¹` into the word `W Wᵛ`**, the uncut
coevaluation being the coevaluation followed by the action of the identity. -/
theorem coev_cut_natural {W Wd : C} (c : 𝟙_ C ⟶ W ⊗ Wd) (e : 𝟙_ C ⟶ 𝟙_ C) :
    (c ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ (W ◁ (ρ_ Wd).inv) =
      ((c ≫ (unitLeft (𝟙 (𝟙_ C)) W ▷ Wd)) ≫ (W ◁ (ρ_ Wd).inv)) ≫
        (lact e (W ⊗ (Wd ⊗ 𝟙_ C)) ≫ ract e (W ⊗ (Wd ⊗ 𝟙_ C))) := by
  have hone : unitLeft (𝟙 (𝟙_ C)) W = 𝟙 W := by
    simp only [unitLeft, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  rw [hone, MonoidalCategory.id_whiskerRight, Category.comp_id]
  simp only [Category.assoc]
  rw [ract_natural, ← Category.assoc (lact e _), lact_natural]
  simp only [Category.assoc]

/-- Two composites agree after scaling their first factors by the same scalar. -/
theorem smul_comp_congr {X Y Z Y' : C} (c : ℂ) {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z}
    (h : a ≫ b = a' ≫ b') : (c • a) ≫ b = (c • a') ≫ b' := by
  rw [Linear.smul_comp, Linear.smul_comp, h]

/-- The two-sided action of an idempotent closed arrow is idempotent. -/
theorem lact_ract_idem (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e) (Z : C) :
    (lact e Z ≫ ract e Z) ≫ (lact e Z ≫ ract e Z) = lact e Z ≫ ract e Z := by
  rw [Category.assoc, ← Category.assoc (ract e Z), ← lact_ract, Category.assoc, ← Category.assoc (lact e Z),
    lact_comp, ract_comp, he]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.PosEY Notation.LPosY_ArgsY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY

/-! ### The cut of `W Wᵛ` by the position of the cell -/

/-- **The cut of `W Wᵛ` by the position of the cell on both sides.** -/
abbrev jPadCut : (ExtCY).wordObj [false, true] ⟶ (ExtCY).wordObj [false, true] :=
  lact (PosEY) ((ExtCY).wordObj [false, true]) ≫ ract (PosEY) ((ExtCY).wordObj [false, true])

/-- The position projection is actual. -/
theorem posE_actual : (PosEY) ∈ (EActY).actual :=
  cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- The position projection is idempotent. -/
theorem posE_idem : (PosEY) ≫ (PosEY) = (PosEY) :=
  cellPosE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- The position of the cell reads as the central projection of the position. -/
theorem posE_hom : (PosEY).hom = (eBY) :=
  (cellPosE_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).trans
    (Y.M.leftPosS_comp_rightPosS Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

/-- The pad cut is actual. -/
theorem jPadCut_actual : Y.jPadCut ∈ (EActY).actual :=
  (EActY).comp_mem (CornerActual.lact_mem (posE_actual Y) _) (ract_mem_of (posE_actual Y) _)

/-- The pad cut is idempotent. -/
theorem jPadCut_idem : Y.jPadCut ≫ Y.jPadCut = Y.jPadCut :=
  lact_ract_idem _ (posE_idem Y) _

set_option maxHeartbeats 430000 in
/-- The two-sided cut of `W Wᵛ` by the position of the cell, read in the bimodules. -/
theorem lact_posE_letters : (lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)).hom =
    lact (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) := by
  change (λ_ _).inv ≫ ((PosEY).hom ▷ _) ≫ (λ_ _).hom = _
  rw [posE_hom Y]
  rfl

set_option maxHeartbeats 430000 in
/-- The right action of the position of the cell on `W Wᵛ`, read in the bimodules. -/
theorem ract_posE_letters : (ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)).hom =
    ract (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) := by
  change (ρ_ _).inv ≫ (_ ◁ (PosEY).hom) ≫ (ρ_ _).hom = _
  rw [posE_hom Y]
  rfl

/-- The right action of the position of the cell reads as that of its central projection. -/
theorem ract_posE_hom (Z : _) : (ract (PosEY) Z).hom = ract (eBY) _ := by
  change (ρ_ _).inv ≫ (_ ◁ (PosEY).hom) ≫ (ρ_ _).hom = _
  rw [posE_hom Y]
  rfl

/-- The right action of the position of the cell as a closed arrow of the words reads as that of its central
projection. -/
theorem ract_lpos_hom (Z : _) : (ract (LPosY).hom Z).hom = ract (eBY) _ := by
  change (ρ_ _).inv ≫ (_ ◁ (PosEY).hom) ≫ (ρ_ _).hom = _
  rw [posE_hom Y]
  rfl

open scoped Notation.crLetterY Notation.TEY

/-! ### The anchor of the chart -/

variable {Y}

/-- The unit of the host on the two probe letters, as a map of the words of the cell. -/
theorem hostLetterUnit_hom : (hostLetterUnit (Y := Y)).hom =
    (λ_ _).inv ≫ (((ExtCY).side true).probe.unit ⊗ₘ ((ExtCY).side false).probe.unit) := rfl

/-- The unit of the host on the two probe letters, read in the bimodules. -/
theorem hostLetterUnit_hom_hom : (hostLetterUnit (Y := Y)).hom.hom =
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius (corner_one Y.O.res))))).inv ≫
      ((ExtCY).Q.unit.hom ⊗ₘ (ExtCY).P.unit.hom) := rfl

set_option maxHeartbeats 400000 in
/-- The unit `ι = η_R ⊗ η_L` of the host on the two probe letters is actual. -/
theorem hostLetterUnit_actual : (hostLetterUnit (Y := Y)).hom ∈ (EActY).actual := by
  rw [hostLetterUnit_hom, MonoidalCategory.tensorHom_def]
  exact (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    ((EActY).comp_mem ((EActY).whiskerRight_mem _ (probeUnit_actual Y true))
      ((EActY).whiskerLeft_mem _ (probeUnit_actual Y false)))

variable (Y)

set_option maxHeartbeats 1800000 in
/-- The target anchor `ι χ` read in the bimodules. -/
theorem hostAnchor_eq : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom.hom =
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius (corner_one Y.O.res))))).inv ≫
      ((ExtCY).Q.unit.hom ⊗ₘ (ExtCY).P.unit.hom) ≫ Y.jHostChart ≫ (padInclY) := by
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, hostLetterUnit_hom_hom, jHostChartL_hom]
  exact Category.assoc _ _ _

/-- **The target anchor `ι χ` of the chart** is `h_R^(-1/2) b^(1/2)` times the coevaluation of `W` cut by the
position of the cell on both sides (Section 15). -/
theorem hostAnchor_hom : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom.hom =
    (cSY) • ((WLY).dualCoev ≫ lact (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) ≫
      ract (eBY) ((WLY) ⊗ BimCat.dualObj (WLY))) :=
  (hostAnchor_eq Y).trans (cellJHostChart_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)

set_option maxHeartbeats 9000000 in
/-- The target anchor as a map of words: the scaled adjoint cap cut by the position of the cell on both sides. -/
theorem hostAnchor_ext : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
    (cSY) • ((EDagY).adjoint (ExtCY).cap ≫ lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true) ≫
      ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)) := by
  have hcap : ((EDagY).adjoint (ExtCY).cap).hom = (WLY).dualCoev := by
    change BimCat.adj ((𝟙 _ ⊗ₘ 𝟙 _) ≫ BimCat.adj (WLY).dualCoev ≫ 𝟙 _) = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id, BimCat.adj_adj_host]
  apply InducedCategory.hom_ext
  rw [hostAnchor_hom Y, ReadWords.smul_hom, InducedCategory.comp_hom, InducedCategory.comp_hom, hcap,
    lact_posE_letters Y, ract_posE_letters Y]
  rfl

set_option maxHeartbeats 2300000 in
/-- **The realization of the target anchor** is the uncut coevaluation of `W Wᵛ`, scaled, followed by the cut of
`W Wᵛ` by the position of the cell on both sides. -/
theorem realize_hostAnchor : (AlphY).realize (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
    ((cSY) • Detectors.Alpha.innerCup (ExtCY) (𝟙 _)) ≫ Y.jPadCut := by
  have hr : (AlphY).rincl (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) = (ExtCY).letter false ◁ (ρ_ ((ExtCY).letter true)).inv :=
    rincl_letterPair _ _ _ _ _
  rw [realize_state (AlphY), hr, hostAnchor_ext Y]
  exact smul_comp_congr _ (coev_cut_natural _ _)

set_option maxHeartbeats 3600000 in
/-- The uncut coevaluation of `W Wᵛ` has a fixed transport. -/
theorem tfix_innerCup_one : TFix Y ((TEY) (Detectors.Alpha.innerCup (ExtCY) (𝟙 _))) := by
  have hone : unitLeft (𝟙 (𝟙_ _)) (ExtCY).W = 𝟙 _ := by
    simp only [unitLeft, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  unfold Detectors.Alpha.innerCup
  rw [hone, MonoidalCategory.id_whiskerRight, Category.comp_id]
  exact tfix_comp (tfix_capAdj (Y := Y))
    (tfix_whiskerLeft ((crLetterY) false) (tfix_rightUnitor_inv ((crLetterY) true)))

/-- **The target anchor of the chart factors** as a state passed literally by the lifts followed by an actual
idempotent (Section 15): the scaled uncut coevaluation and the cut by the position of the cell. -/
theorem cutState_hostAnchor : CutState (Y := Y) (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) :=
  ⟨_, _, realize_hostAnchor Y, tfix_smul' (tfix_innerCup_one Y) _,
    fun y => Passage.transparent_smul _ ((Y.codeLifts y).lift_transparent
      (Detectors.Alpha.innerCup_transparent _ (ChainData.FamilyLaws.mate (D := ExtCY) (S := (ExtCY).side) _)
        (ChainCore.unitCommutes_id _))),
    jPadCut_actual Y, jPadCut_idem Y⟩

/-! ### The Gram of the anchor and the absorption of the position -/

set_option maxHeartbeats 950000 in
/-- **The Gram of the target anchor** is `|h_R^(-1/2) b^(1/2)|² q` times the position of the cell. -/
theorem hostAnchor_gram :
    (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) ≫ (AWY).adjoint (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) =
      ((cSY) * star (cSY) * (q : ℂ)) • (LPosY) := by
  have hg := cellJHostChart_unit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  change (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom.hom ≫
      BimCat.adj (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom.hom = ((cSY) * star (cSY) * (q : ℂ)) • (PosEY).hom
  rw [hostAnchor_eq Y, posE_hom Y]
  exact hg

set_option maxHeartbeats 1200000 in
/-- **The realization of the chart absorbs the position of the cell on the right.** -/
theorem realize_jHostChartL_ract :
    (AlphY).realize Y.jHostChartL.hom ≫ ract ((AlphY).realize (LPosY).hom) _ = (AlphY).realize Y.jHostChartL.hom := by
  have ha := cellJHostChart_ract Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  rw [realize_closed (AlphY)]
  refine realize_ract_of_ract (AlphY) _ _ (InducedCategory.hom_ext ?_)
  rw [InducedCategory.comp_hom, jHostChartL_hom, ract_lpos_hom Y]
  exact ha

/-! ### The slot-conjugate class of the chart and its cut squares -/

include Y in
/-- The scale of the host anchor is nonzero. -/
theorem hostAnchor_scale_ne : (cSY) * star (cSY) * (q : ℂ) ≠ 0 := by
  have h1 : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ 0 := by
    have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨S.charts.right.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  have h2 : chartUnitScale (Fin q) pair.leftSupport ≠ 0 := by
    have : Nonempty (Fin q) := ⟨⟨0, Y.positive⟩⟩
    have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨S.charts.left.referenceClass⟩
    have hq : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
      rw [Fintype.card_fin]; exact_mod_cast Y.positive.ne'
    exact mul_ne_zero (mul_ne_zero (hadamardClassScale_ne_zero' _) (hadamardClassScale_ne_zero' _)) hq
  have hc : (cSY) ≠ 0 := mul_ne_zero h1 h2
  exact mul_ne_zero (mul_ne_zero hc (star_ne_zero.mpr hc)) (by exact_mod_cast Y.positive.ne')

variable {Y}

/-- **B2 at the chart of the host letters** (Lemma 15.16 at the position of the cut): for the chart `χ` of
the host letters on the pad followed by the inclusion of the pad into `W Wᵛ`, actual, the realization of `χ` and its
slot-conjugate class are natural for the lifts of the cell, from the anchor `ι ↦ ι χ`. -/
theorem conjLift_jHostChartL (hh : Y.jHostChartL.hom ∈ (EActY).actual) :
    ConjLiftForm (Y := Y) (Y.realizeWire Y.jHostChartL) :=
  conjLift_of_cutAnchorZ hh rfl cutState_hostLetterUnit (cutState_hostAnchor Y)
    ((EActY).adjoint_mem ((EActY).comp_mem hostLetterUnit_actual hh)) (hostAnchor_scale_ne Y) (posE_actual Y)
    (InducedCategory.hom_ext (posE_idem Y)) (hostAnchor_gram Y) (realize_jHostChartL_ract Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
