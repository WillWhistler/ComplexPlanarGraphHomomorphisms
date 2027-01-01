module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPlaceGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSelfCable
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRangeCross
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordCableCut
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPairMid
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# `r_(J,C)` keeps the cut range on its pair output (Lemma 15.17)

Lemma 15.17 (the passage of the pair through the third letter; the cut range natural for
the passages of the word through the wires), Lemma 15.17 (the passage of a word through a word is the
cable of the passages through its letters), Section 15.

* `cutConj_comp_range`: a cut inside a conjugated idempotent range lies in it;
* `RNatCell.jCutRange_comp_range`: the cut range lies in the range `J′`;
* `RNatCell.jCutRange_mulRaw_closed`: the cut range is closed under the product before the cut;
* `RNatCell.jCutRange_pair3_keep`: **after the cut range on the passing pair, `r_(J,C)` keeps the cut range on its
  pair output**: on the cut range `r_(J,C)` is the crossing of the pair by the passage of the host through the host,
  which the realization of the word of the two probes carries to the cable of the passages of the pair through the
  realization word; the cut range is natural for that cable, and the realization is a retraction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- **A cut inside a conjugated range lies in it**: for a retraction `aI` of `I` and an idempotent conjugate
`aI R I`, the conjugate of `D₂ (aI R I)` composed with `aI R I` is itself. -/
theorem cutConj_comp_range {𝒞 : Type*} [Category 𝒞] {A B : 𝒞} (I : A ⟶ B) (aI : B ⟶ A) (hI : I ≫ aI = 𝟙 A)
    (D₂ : B ⟶ B) (R : A ⟶ A) (hRR : (aI ≫ R ≫ I) ≫ (aI ≫ R ≫ I) = aI ≫ R ≫ I) :
    (aI ≫ (I ≫ (D₂ ≫ (aI ≫ R ≫ I)) ≫ aI) ≫ I) ≫ (aI ≫ R ≫ I) = aI ≫ (I ≫ (D₂ ≫ (aI ≫ R ≫ I)) ≫ aI) ≫ I := by
  simp only [Category.assoc, reassoc_of% hI] at hRR ⊢
  rw [hRR]

/-- **A crossing of a pair carried by a retraction to the cable of the pair keeps a projection natural for that
cable** (Lemma 15.17): if `(A ◁ ι) H = S (ι ▷ A)`, `ι` has a left inverse, `R` is idempotent and natural for the cable
`α (A ◁ H) α⁻¹ (H ▷ A) α` of the pair, then after `R ▷ A` the crossing `α (A ◁ S) α⁻¹ (S ▷ A) α` keeps `R` on its pair
output. -/
theorem pairCross_keep_of_cable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A W : 𝒞} (R : A ⊗ A ⟶ A ⊗ A)
    (ι : A ⟶ W) (aι : W ⟶ A) (hι : ι ≫ aι = 𝟙 A) (H : A ⊗ W ⟶ W ⊗ A) (Sw : A ⊗ A ⟶ A ⊗ A)
    (hrel : (A ◁ ι) ≫ H = Sw ≫ (ι ▷ A))
    (hnat : (R ▷ W) ≫ ((α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫ (α_ W A A).hom) =
      ((α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫ (α_ W A A).hom) ≫ (W ◁ R))
    (hRR : R ≫ R = R) :
    ((R ▷ A) ≫ ((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom)) ≫ (A ◁ R) =
      (R ▷ A) ≫ ((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom) := by
  have hpc := pairCable_restrict ι H Sw hrel
  have key : (((R ▷ A) ≫ ((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom)) ≫ (A ◁ R)) ≫
      (ι ▷ (A ⊗ A)) =
      ((R ▷ A) ≫ ((α_ A A A).hom ≫ (A ◁ Sw) ≫ (α_ A A A).inv ≫ (Sw ▷ A) ≫ (α_ A A A).hom)) ≫ (ι ▷ (A ⊗ A)) := by
    simp only [Category.assoc]
    rw [whisker_exchange]
    have hpc' := hpc
    simp only [Category.assoc] at hpc'
    have hnat' := hnat
    simp only [Category.assoc] at hnat'
    rw [← reassoc_of% hpc', ← hpc', ← hnat', whisker_exchange_assoc, ← comp_whiskerRight_assoc, hRR]
  have k2 := congrArg (· ≫ (aι ▷ (A ⊗ A))) key
  simp only [Category.assoc, ← comp_whiskerRight, hι, id_whiskerRight, Category.comp_id] at k2
  simpa only [Category.assoc] using k2

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y Notation.RawY
  Notation.PLY_PWY_etc Notation.RgY Notation.T0Y_2 Notation.HWCY Notation.QPY_2

variable (Dm : (CoY) ⟶ (CoY))

set_option maxHeartbeats 4000000 in
/-- **The cut range lies in the range `J′`** at the cell, from the reading of `Λ` at a fine cut. -/
theorem jCutRange_comp_range (c : FineCut Y.d.conjMirror) (hv : HvY) : (JCRY Dm) ≫ (RgY) = (JCRY Dm) := by
  have hΛr := cellJLambda_reads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos hv
  have hΛ := cellJLambda_coord Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c
  have hRg := cJRange_idem_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
    hΛr hΛ
  exact cutConj_comp_range _ _ (cellJIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) _ _ hRg

set_option maxHeartbeats 4000000 in
/-- **After the cut range on the passing pair, `r_(J,C)` keeps the cut range on its pair output** (Lemma 15.17). -/
theorem jCutRange_pair3_keep (hE : Y.JCutWireNat Dm) (c : FineCut Y.d.conjMirror) (hv : HvY)
    (hRR : (JCRY Dm) ≫ (JCRY Dm) = (JCRY Dm)) :
    (((JCRY Dm) ▷ (PLY)) ≫ (Pair3Y)) ≫ ((PLY) ◁ (JCRY Dm)) = ((JCRY Dm) ▷ (PLY)) ≫ (Pair3Y) := by
  have hr := Y.jCutRange_comp_range Dm c hv
  have hRT0 := cJRange_comp_cellT0 Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hRT : (JCRY Dm) ≫ (T0Y) = (JCRY Dm) :=
    (congrArg (· ≫ (T0Y)) hr.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((JCRY Dm) ≫ ·) hRT0).trans hr))
  have hP3 := cellJPair3_eq_wireCross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hrel := cellHostWireCable_relates Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hnat := Detectors.Alpha.objNatural_cablePassage (fun b => Y.jCutRange_objNatural Dm hE b)
    ((AlphY).rword (PWY))
  have hcab := Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtCY) (fun b => QPY b) (fun b => QPY b)
    ((AlphY).rword (PWY))
  -- the cut range is natural for the cable of the pair
  have hnat' : ((JCRY Dm) ▷ _) ≫ ((CabQY).tensorLeft (CabQY)).map =
      ((CabQY).tensorLeft (CabQY)).map ≫ (_ ◁ (JCRY Dm)) :=
    (congrArg (fun z => ((JCRY Dm) ▷ _) ≫ z) hcab).symm.trans
      (hnat.trans (congrArg (fun z => z ≫ (_ ◁ (JCRY Dm))) hcab))
  -- on the cut range r_(J,C) is the pair crossing
  have hX : ((JCRY Dm) ▷ (PLY)) ≫ (Pair3Y) = ((JCRY Dm) ▷ (PLY)) ≫ ((α_ (PLY) (PLY) (PLY)).hom ≫
      ((PLY) ◁ (HWCY)) ≫ (α_ (PLY) (PLY) (PLY)).inv ≫ ((HWCY) ▷ (PLY)) ≫ (α_ (PLY) (PLY) (PLY)).hom) :=
    (congrArg (((JCRY Dm) ▷ (PLY)) ≫ ·) hP3.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (PLY)) hRT))))
  have hk := pairCross_keep_of_cable (JCRY Dm) (rWY) ((EDagY).adjoint (rWY)) ((AlphY).rincl_iso (PWY))
    (CabQY).map (HWCY) hrel hnat' hRR
  exact (congrArg (· ≫ ((PLY) ◁ (JCRY Dm))) hX).trans (hk.trans hX.symm)

set_option maxHeartbeats 4000000 in
/-- **The cut range is closed under the product before the cut** at the cell (Lemma 15.17: so the product restricts to
J): the cut range followed by the product lands in `J′` (read from the carriers of the fine cut), lies in `J′`, and
`J′` is closed under the product. -/
theorem jCutRange_mulRaw_closed (c : FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj}
    {Dc : c.cHost ⟶ c.cHost} (hc : CERY c Dm Dw Dc) (hv : HvY)
    (hcab : JCabY c) :
    ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) ≫ (JCRY Dm) = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) := by
  have hc1 := cellJCutRange_closeOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c hc hv hcab
  have hΛr := cellJLambda_reads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos hv
  have hΛ := cellJLambda_coord Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c
  have hRg := cJRange_idem_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c hΛr hΛ
  have hr : (JCRY Dm) ≫ (RgY) = (JCRY Dm) :=
    cutConj_comp_range _ _ (cellJIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
      Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) _ _ hRg
  have hcab' := hcab
  obtain ⟨T, hT, hTc⟩ := hcab'
  have hold := cJUncutRange_pairMul_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c hΛr hΛ hT hTc
  have hJJ : (JCRY Dm) ⊗ₘ (JCRY Dm) = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ ((RgY) ⊗ₘ (RgY)) := by
    rw [tensorHom_comp_tensorHom, hr]
  calc ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) ≫ (JCRY Dm) = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) ≫ (RgY) := hc1
    _ = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ ((RgY) ⊗ₘ (RgY)) ≫ (RawY) ≫ (RgY) :=
      (congrArg (fun z => z ≫ (RawY) ≫ (RgY)) hJJ).trans (Category.assoc _ _ _)
    _ = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ ((RgY) ⊗ₘ (RgY)) ≫ (RawY) :=
      congrArg (fun z => ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ z) hold
    _ = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ (RawY)) hJJ.symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
