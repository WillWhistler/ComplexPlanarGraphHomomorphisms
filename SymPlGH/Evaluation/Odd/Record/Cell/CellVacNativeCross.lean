module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Fine.TwistPairCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The native twist of the two vacua at the cell is the compressed joint crossing (Section 15)

Section 15 (on matching corners the neutral crossing through a fine probe is the native
one; two passages of a probe through a lift with a common literal state agree on the vacuum; the
joint crossing `C : P Q → Q P`), Lemma 15.16 (the twisted vacuum `A_0 ⊗_τ D_0`).

At the cell of the last pair of slots, for the vacuum lifts of the two probes:

* `cellVacJointLift`: the passage of the left probe through the letter of the vacuum lift of the mirror probe by the
  joint crossing, the restriction of the joint crossing to the vacuum of the mirror probe (Section 15); it is actual,
  natural for the product of the left probe, flips its unit and passes the state of the letter literally;
* `cellVacCompareJoint`: **the passage of the left probe through the realized vacuum lift of the mirror probe and the
  passage by the joint crossing have equal compressions to the vacuum of the left probe** (`Shores.extPadding_compare`
  with `cellCarrierPass_vacuumAgree`, Section 15 at the frame);
* `cellVacLiftCross_eq`: **the crossing of the vacuum lift of the left probe through the vacuum lift of the mirror
  probe is the joint crossing compressed to the two letters**: the native twist of the two vacua is the twist of the
  host `P_t ⊗_τ P_f` restricted to the vacua.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hac

without_info_trees
open scoped RNatCell.Notation.hunitc

without_info_trees
open scoped RNatCell.Notation.hkc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.EActC_2

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.Alph

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Fam

without_info_trees
open scoped Notation.RT

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped RNatCell.Notation.hsdR

without_info_trees
open scoped RNatCell.Notation.hacR

without_info_trees
open scoped RNatCell.Notation.hunitR

without_info_trees
open scoped RNatCell.Notation.hkR

without_info_trees
open scoped Notation.LinclC

without_info_trees
open scoped Notation.LwordC

without_info_trees
open scoped Notation.LstC

without_info_trees
open scoped RNatCell.Notation.TWc

without_info_trees
open scoped Notation.CrossE

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VJL" => cellVacJointLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw hVe hpe hVz

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VJR" => cellVacJoint_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw hVe hpe hVz

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- The vacuum of the mirror probe, as the range projection of the inclusion of its letter, passes the joint
crossing. -/
theorem cellVacJoint_rule :
    (((ExtC).side false).probe.obj ◁ ((EDagC).adjoint ((Vac) true).ι ≫ ((Vac) true).ι)) ≫ (TWc).passage.map =
      (TWc).passage.map ≫ (((EDagC).adjoint ((Vac) true).ι ≫ ((Vac) true).ι) ▷ ((ExtC).side false).probe.obj) := by
  have e : (EDagC).adjoint ((Vac) true).ι ≫ ((Vac) true).ι = ((Vac) true).E := ((Vac) true).proj
  have h := cellLastCross_vacR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  exact (congrArg (fun z => (((ExtC).side false).probe.obj ◁ z) ≫ (CrossE)) e).trans
    (h.trans (congrArg (fun z => (CrossE) ≫ (z ▷ ((ExtC).side false).probe.obj)) e.symm))

/-- The vacuum of the left probe, as the range projection of the inclusion of its letter, passes the joint crossing
on its passing strand. -/
theorem cellVacJoint_ruleL :
    (((EDagC).adjoint ((Vac) false).ι ≫ ((Vac) false).ι) ▷ ((ExtC).side true).probe.obj) ≫ (CrossE) =
      (CrossE) ≫ (((ExtC).side true).probe.obj ◁ ((EDagC).adjoint ((Vac) false).ι ≫ ((Vac) false).ι)) := by
  have e : (EDagC).adjoint ((Vac) false).ι ≫ ((Vac) false).ι = ((Vac) false).E := ((Vac) false).proj
  have h := cellLastCross_vacL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  exact (congrArg (fun z => (z ▷ ((ExtC).side true).probe.obj) ≫ (CrossE)) e).trans
    (h.trans (congrArg (fun z => (CrossE) ≫ (((ExtC).side true).probe.obj ◁ z)) e.symm))

/-- **The passage of the left probe through the letter of the vacuum lift of the mirror probe by the joint
crossing**: the restriction of the joint crossing to the vacuum of the mirror probe. -/
def cellVacJointLift : Passage (EDagC) ((ExtC).side false).probe.obj ((Lifts) true).range :=
  (TWc).passage.restrictCarrier ((Vac) true).ι ((Vac) true).iso
    (cellVacJoint_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

/-- The passage by the joint crossing through the vacuum letter is actual. -/
theorem cellVacJointLift_actual : (VJL).map ∈ (EActC).actual :=
  (EActC).comp_mem ((EActC).whiskerLeft_mem _ ((Vac) true).actual)
    ((EActC).comp_mem (cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
      ((EActC).whiskerRight_mem _ ((EActC).adjoint_mem ((Vac) true).actual)))

/-- The passage by the joint crossing through the vacuum letter is natural for the product of the left probe. -/
theorem cellVacJointLift_mulNatural : (VJL).MulNatural ((ExtC).side false).probe :=
  Detectors.Alpha.mulNatural_restrictCarrier _ _ _ _ (VJR) (TWc).nat_l

/-- The passage by the joint crossing through the vacuum letter flips the unit of the left probe. -/
theorem cellVacJointLift_unitFlip : (VJL).UnitFlip ((ExtC).side false).probe :=
  Detectors.Alpha.unitFlip_restrictCarrier _ _ _ _ (VJR) (TWc).unitL

/-- The passage by the joint crossing through the vacuum letter passes the state of the letter literally. -/
theorem cellVacJointLift_transparent : (VJL).Transparent (LstC true) := by
  refine Detectors.transparent_restrictCarrier _ _ _ (VJR) _ ?_
  have e : (LstC true) ≫ ((Vac) true).ι = ((ExtC).side true).probe.unit := ((Vac) true).state
  exact (congrArg (fun v => (TWc).passage.Transparent v) e).mpr (TWc).unit_r'

include h_vv lxfer in
/-- **The passage of the left probe through the realized vacuum lift of the mirror probe and the passage by the joint
crossing have equal compressions to the letter of the vacuum lift of the left probe** (Section 15, with the comparison
of two passages at the frame, `Shores.extPadding_compare`). -/
theorem cellVacCompareJoint :
    (((Vac) false).ι ▷ ((Lifts) true).range) ≫
        Detectors.Alpha.probeCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false true ≫
        (((Lifts) true).range ◁ (EDagC).adjoint ((Vac) false).ι) =
      (((Vac) false).ι ▷ ((Lifts) true).range) ≫ (VJL).map ≫
        (((Lifts) true).range ◁ (EDagC).adjoint ((Vac) false).ι) := by
  by_cases h0 : (LstC true) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := ExtC) (S := (ExtC).side) (side := id) (Retr) (Lifts) (URet) (Fix)
        true h0)
  have rule := cellRuleL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (Lifts) (Fix) true h0
  have hι : (rlc (.D false)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) (rlc (.D false)).base).hom = (hostc).k := by
    change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact (Shc).extPadding_compare (rlc) false (hac) (hunitc) (hsdc) hι (hostc).kiso (hostc).krange (hostc).hpA (hkc)
    (hostc).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false true rule)
    (VJL)
    (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false true)
    (cellVacJointLift_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) false true rule))
    ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) false true rule))
    ((mulNatural_iff_rel _ _).mp (cellVacJointLift_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz))
    ((unitFlip_iff_rel _ _).mp (cellVacJointLift_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz))
    (LstC true) h0
    (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) (Fix)
      (Hut) false true rule)
    (cellVacJointLift_transparent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw hVe hpe hVz)
    ((Vac) false).ι (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw false) (M.leftVacuum d).hom (d.vacuumProj_hermitian false).eq (d.vacuumProj_idem false).eq
    (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀))
    ((cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      false).trans (cellVacE_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw))
    (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
      cellCarrierPass_vacuumAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv (RT true) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂)

/-- A crossing whiskered on both sides by maps of its two factors is the crossing between the tensor products. -/
theorem cross_tensor_sandwich {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A A' B B' : 𝒞} (a : A ⟶ A') (b : B ⟶ B')
    (c : A' ⊗ B' ⟶ B' ⊗ A') (b' : B' ⟶ B) (a' : A' ⟶ A) :
    (a ▷ B) ≫ ((A' ◁ b) ≫ c ≫ (b' ▷ A')) ≫ (B ◁ a') = (a ⊗ₘ b) ≫ c ≫ (b' ⊗ₘ a') := by
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]

include h_vv lxfer in
/-- **The crossing of the vacuum lift of the left probe through the vacuum lift of the mirror probe is the joint
crossing compressed to the two letters** (Lemma 15.16): the native twist of the two vacua is the twist of
the host restricted to the vacua. -/
theorem cellVacLiftCross_eq :
    Detectors.Alpha.liftCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false true =
      (((Vac) false).ι ⊗ₘ ((Vac) true).ι) ≫ (CrossE) ≫
        ((EDagC).adjoint ((Vac) true).ι ⊗ₘ (EDagC).adjoint ((Vac) false).ι) := by
  have h1 := ((Vac) false).liftCross_eq (Real) true
  have h2 := cellVacCompareJoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz
  exact h1.trans (h2.trans (cross_tensor_sandwich _ _ _ _ _))

end SymPlGH.Evaluation.Odd.Record
