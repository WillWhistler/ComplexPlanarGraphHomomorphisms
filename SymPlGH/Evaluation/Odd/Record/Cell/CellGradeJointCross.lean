module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Fine.TwistPairCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The joint crossing on the total-zero lifts of the cell (Section 15)

Lemma 15.16 (the joint crossing `C` of the two probes, a twist with both unit flips),
Lemma 15.16 (the projection rule), Lemma 15.16 (two passages of a probe through an object with a
common literal state agree on the total-zero words), Lemma 15.16 (the passage of a word of the grade
code through the code is the cable of the fine passages).

* `Shores.passRule`: **(Lemma 15.16) for any actual passage of a descended probe** flipping its unit: an actual
  self-adjoint idempotent fixing a nonzero literally passed state passes it (`Shores.extPadding_projectionRule`).

At the cell of the last pair of slots:

* `cellJointPow`: the passage of the left probe through the square `Q ⊗ (Q ⊗ 𝟙)` of the mirror probe by the joint
  crossing, factor after factor; actual, natural for the product of the left probe, flipping its unit, and passing the
  tensor of the units of the mirror probe literally;
* `cellJointPow_rule`: **the total-zero pair of the mirror probe passes it** (`Shores.passRule` at the left shore);
* `cellJointLift`: its restriction to the total-zero lift of the mirror probe, with the same laws;
* `cellPDDCompareL_of`: **(Section 15) on the square of the left probe at its total-zero lift for any second passage**:
  the passage of the square through a realized lift and the square of any actual passage of the left probe through the
  lift, natural for the product and the unit and passing the state of the lift, agree on the total-zero lift.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains ReadWords Detectors

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)

set_option maxHeartbeats 330000 in
/-- **The projection rule of Lemma 15.16 for an actual passage of a descended probe** (Lemma 13.3): for a probe `Pr`
that is the descended probe of the shore `t` read with the projection letters, an actual self-adjoint idempotent of
an object, fixing a nonzero state that an actual passage of the probe flipping its unit passes literally, passes that
passage. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.passRule
    {act : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (hfin : ActualFiniteRays act) (t : τ)
    {Pr : FrobeniusAlgebra (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (hprobe : Pr = frobeniusInl (B' := projRead (act₀ := act₀))
      ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t)))
    (hm : Pr.mul ∈ act.actual) (hu : Pr.unit ∈ act.actual)
    {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
    (ι : (Sh.sh t).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
    (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (pF : UnitCommutes (Sh.sh t).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh t).S.A.SnakeDual)
    {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w) (hw0 : w ≠ 0)
    (hD : (Sh.sh t).S.X.DF.unit ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft (Sh.sh t).S.G.p (FO R hV hp P pP))
    (W : Matrix Y Y ℂ) {c : ℂ} (hW : W * Wᴴ = c • 1) (hc : c ≠ 0)
    (hread : ∀ Z : BimCat (cornerRefFrobenius hV), unitRight (Sh.sh t).S.G.p Z = 𝟙 Z →
      presentCutRight₂ R hV hp P Z pP ι *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((Sh.sh t).S.X.DF.unit ≫ BimCat.adj (Sh.sh t).S.X.DF.mul)) ≫
          (α_ Z (Sh.sh t).S.X.DF.obj (Sh.sh t).S.X.DF.obj).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (z : Z.bim.ι) => if q.1 = z then W q.2.1 q.2.2 else 0)
    {A : Words (extRead act₀ Sh.read)}
    (pr : Passage (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) Pr.obj A)
    (hr : pr.map ∈ act.actual) (hflip : pr.UnitFlip Pr) {J : A ⟶ A} (hJ : J ∈ act.actual) (idem : J ≫ J = J)
    (adj : (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint J = J)
    (y : 𝟙_ (Words (extRead act₀ Sh.read)) ⟶ A) (transparent : pr.Transparent y) (fix : y ≫ J = y) (hy : y ≠ 0) :
    (Pr.obj ◁ J) ≫ pr.map = pr.map ≫ (J ▷ Pr.obj) := by
  subst hprobe
  have hflip' := hflip
  unfold Passage.UnitFlip at hflip'
  rw [Sh.frobeniusInl_unit act₀ t] at hflip'
  have hcupEq : (InducedCategory.homMk ((Sh.sh t).S.X.unitP ≫ BimCat.adj (Sh.sh t).S.X.mulP) :
      𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t)) ⊗ .letter (Sum.inl (.P t))) =
      (frobeniusInl (B' := projRead (act₀ := act₀)) ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).unit ≫
        (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
          (frobeniusInl (B' := projRead (act₀ := act₀))
            ((Sh.liftProbe t).toFrobeniusP' (Sh.liftEA_evNorm t))).mul := by
    rw [Sh.frobeniusInl_unit act₀ t, Sh.frobeniusInl_mul act₀ t]
    rfl
  have hcoev : (InducedCategory.homMk ((Sh.sh t).S.X.unitP ≫ BimCat.adj (Sh.sh t).S.X.mulP) :
      𝟙_ (Words (extRead act₀ Sh.read)) ⟶ .letter (Sum.inl (.P t)) ⊗ .letter (Sum.inl (.P t))) ∈ act.actual := by
    rw [hcupEq]
    exact act.comp_mem hu (act.adjoint_mem hm)
  exact Sh.extPadding_projectionRule R hV hp act₀ P pP t ι iso range pF hsd hfin pr hr hJ idem adj y transparent fix
    hy hw hw0 hD hflip' hcoev W hW hc hread

end SymPlGH.Evaluation.Odd.Fine

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (vtens stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Alpha (AnchorLaw)
open SymPlGH.Evaluation.Odd.Detectors.Density (vecOf)
open scoped Kronecker


without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped RNatCell.Notation.Corec

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.h₀c

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped RNatCell.Notation.hsdR

without_info_trees
open scoped RNatCell.Notation.hac

without_info_trees
open scoped RNatCell.Notation.hunitc

without_info_trees
open scoped RNatCell.Notation.hkc

without_info_trees
open scoped RNatCell.Notation.hacR

without_info_trees
open scoped RNatCell.Notation.hunitR

without_info_trees
open scoped RNatCell.Notation.hkR

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.EActC_3

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped RNatCell.Notation.PadL

without_info_trees
open scoped RNatCell.Notation.PadR

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped RNatCell.Notation.ΦL

without_info_trees
open scoped RNatCell.Notation.ΦR

without_info_trees
open scoped RNatCell.Notation.TWc

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JP" => cellJointPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => cellJointLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JR" => cellJointPow_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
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


/-! ### The joint crossing through the square of the mirror probe -/

without_info_trees
variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **The passage of the left probe through the square of the mirror probe by the joint crossing**, factor after
factor. -/
def cellJointPow : Passage (EDagC) ((ExtC).side false).probe.obj (((ExtC).side true).power 2) :=
  (TWc).passage.cable ((TWc).passage.cable (Passage.throughUnit _))

/-- The passage by the joint crossing is natural for the product of the left probe. -/
theorem cellJointPow_mulNatural :
    (cellJointPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).MulNatural
      ((ExtC).side false).probe :=
  Detectors.cable_mulNatural _ (TWc).nat_l
    (Detectors.cable_mulNatural _ (TWc).nat_l (Detectors.throughUnit_mulNatural _))

/-- The passage by the joint crossing flips the unit of the left probe. -/
theorem cellJointPow_unitFlip :
    (cellJointPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).UnitFlip
      ((ExtC).side false).probe :=
  Detectors.cable_unitFlip _ (TWc).unitL (Detectors.cable_unitFlip _ (TWc).unitL (Detectors.throughUnit_unitFlip _))

/-- The passage by the joint crossing passes the tensor of the units of the mirror probe literally. -/
theorem cellJointPow_transparent :
    (cellJointPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).Transparent
      (((ExtC).side true).unitPow 2) := by
  have h0 : (Passage.throughUnit (d := EDagC) ((ExtC).side false).probe.obj).Transparent (𝟙 _) := by
    unfold Passage.Transparent Passage.throughUnit
    simp
  exact Passage.transparent_cable (TWc).unit_r' (Passage.transparent_cable (TWc).unit_r' h0)

/-- The passage by the joint crossing is actual. -/
theorem cellJointPow_actual :
    (cellJointPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).map ∈
      (EActC).actual :=
  Detectors.cable_actual (cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    (Detectors.cable_actual (cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz) (Detectors.throughUnit_actual _))

/-- **The total-zero pair of the mirror probe passes the joint crossing** (Lemma 15.16 at the left shore,
Lemma 13.3): the projection `P_DD` on the square of the mirror probe is actual, fixes the tensor of the units,
which the passage by the joint crossing passes literally, and the passage is actual and flips the unit of the left
probe. -/
theorem cellJointPow_rule :
    (((ExtC).side false).probe.obj ◁ ((PLift) true).proj) ≫ (JP).map =
      (JP).map ≫ (((PLift) true).proj ▷ ((ExtC).side false).probe.obj) := by
  by_cases hy : ((ExtC).side true).unitPow 2 = 0
  · refine Detectors.Alpha.eq_of_unit_id_zero _ _ ?_
    rw [← Detectors.Alpha.unitPow_ruPow (D := ExtC) (S := (ExtC).side) (Retr) (URet) true 2, hy,
      Limits.zero_comp]
  exact (Shc).passRule O.res hV hp (actc) (ExtC).finite false
    (cell_ext_probe M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (ChainData.FamilyLaws.mul_actual (D := ExtC) (S := (ExtC).side) false)
    (ChainData.FamilyLaws.unit_actual (D := ExtC) (S := (ExtC).side) false)
    (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) (hostc).k (hostc).kiso (hostc).krange
    (hostc).hpA (hsdc) (M.leftSide.ones_passesLiterally O hV hp pDL) M.leftSide.onesCol_S_ne_zero
    (M.leftSide.cut_unit_seed O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true r₀)) 1
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul]) one_ne_zero
    (fun Z hZ => M.leftSide.cut_cup_reads O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true r₀) Z hZ)
    (JP) (cellJointPow_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw hVe hpe hVz)
    (cellJointPow_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
    ((PLift) true).proj_actual ((PLift) true).proj_idem ((PLift) true).proj_adjoint _
    (cellJointPow_transparent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw hVe hpe hVz)
    (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true) hy

/-- **The passage of the left probe through the total-zero lift of the mirror probe by the joint crossing**: the
restriction of the passage through the square. -/
def cellJointLift : Passage (EDagC) ((ExtC).side false).probe.obj ((PLift) true).range :=
  (JP).restrictCarrier ((PLift) true).incl ((PLift) true).incl_iso
    (cellJointPow_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
        hpe hVz)

/-- The passage by the joint crossing through the total-zero lift is actual. -/
theorem cellJointLift_actual : (JL).map ∈ (EActC).actual :=
  (EActC).comp_mem ((EActC).whiskerLeft_mem _ ((PLift) true).incl_actual)
    ((EActC).comp_mem (cellJointPow_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw hVe hpe hVz)
      ((EActC).whiskerRight_mem _ ((EActC).adjoint_mem ((PLift) true).incl_actual)))

/-- The passage by the joint crossing through the total-zero lift is natural for the product of the left probe. -/
theorem cellJointLift_mulNatural : (JL).MulNatural ((ExtC).side false).probe :=
  Detectors.Alpha.mulNatural_restrictCarrier _ _ _ _ (JR)
    (cellJointPow_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)

/-- The passage by the joint crossing through the total-zero lift flips the unit of the left probe. -/
theorem cellJointLift_unitFlip : (JL).UnitFlip ((ExtC).side false).probe :=
  Detectors.Alpha.unitFlip_restrictCarrier _ _ _ _ (JR)
    (cellJointPow_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)

/-- The passage by the joint crossing through the total-zero lift passes the state of the lift literally. -/
theorem cellJointLift_transparent :
    (JL).Transparent (((ExtC).side true).unitPow 2 ≫ (EDagC).adjoint ((PLift) true).incl) := by
  have e : (((ExtC).side true).unitPow 2 ≫ (EDagC).adjoint ((PLift) true).incl) ≫ ((PLift) true).incl =
      ((ExtC).side true).unitPow 2 :=
    (Category.assoc _ _ _).trans (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw true)
  have h := cellJointPow_transparent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw hVe hpe hVz
  rw [← e] at h
  exact Detectors.transparent_restrictCarrier _ _ _ (JR) _ h

/-! ### Two passages of the left probe through a lift compared on its total-zero lift -/

section Compare


without_info_trees
open scoped Notation.LstX

without_info_trees
open scoped Notation.RTX

without_info_trees
variable {Ξ : Type} {σ : Ξ → Bool} (X : ∀ x, Detectors.TotalZeroLift ((ExtC).side (σ x)))
  (fix : ∀ x, ((ExtC).side (σ x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (σ x)).unitPow (X x).n)

include h_vv lxfer fix in
/-- **(Section 15) on the square of the left probe at its total-zero lift, for any second passage** (Lemma 15.16 at
the frame of the cell): the passage of `P ⊗ (P ⊗ 𝟙)` through a realized lift `y` and the square of any actual passage
of the left probe through `y`, natural for the product and the unit of the probe and passing the state of `y`
literally, have equal compressions to the total-zero lift of the left probe (`Shores.extPadding_compare_pair` as in
`cellPDDCompareL`). -/
theorem cellPDDCompareL_of (y : Ξ) (cP : Passage (EDagC) ((ExtC).side false).probe.obj (X y).range)
    (hA : cP.map ∈ (EActC).actual) (hmul : cP.MulNatural ((ExtC).side false).probe)
    (hunit : cP.UnitFlip ((ExtC).side false).probe) (htr : cP.Transparent (LstX y)) :
    (((PLift) false).incl ▷ (X y).range) ≫
        Detectors.Alpha.powerCross (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false ((PLift) false).n y ≫
        ((X y).range ◁ (EDagC).adjoint ((PLift) false).incl) =
      (((PLift) false).incl ▷ (X y).range) ≫ (((ExtC).side false).powerThrough cP ((PLift) false).n).map ≫
        ((X y).range ◁ (EDagC).adjoint ((PLift) false).incl) := by
  by_cases h0 : (LstX y) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := ExtC) (S := (ExtC).side) (side := σ) (Retr) X (URet) fix y h0)
  have rule := cellRuleL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
    y h0
  have hι : (rlc (.D false)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) (rlc (.D false)).base).hom = (hostc).k := by
    change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  refine (coord_isometry_of_map (Φ := ΦL)
    (rightUnitorConj_adjoint (Coord.hom_ext (M.leftPDD d).conjTranspose))
    (rightUnitorConj_idem (Coord.hom_ext (M.leftPDD d).idem))).elim fun Xo hX => hX.elim fun u hu => ?_
  have hrd := cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  exact (congrArg (fun t => (((PLift) false).incl ▷ (X y).range) ≫ t ≫
      ((X y).range ◁ (EDagC).adjoint ((PLift) false).incl))
    (Detectors.Alpha.powerCross_eq (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false _ y rule)).trans
    ((Shc).extPadding_compare_pair (rlc) false (hac) (hunitc) (hsdc) hι (hostc).kiso (hostc).krange (hostc).hpA (hkc)
      (hostc).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
      (Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false y rule) cP
      (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false y) hA
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X false y rule))
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X false y rule))
      ((mulNatural_iff_rel _ _).mp hmul) ((unitFlip_iff_rel _ _).mp hunit)
      (LstX y) h0
      (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix (Hut)
        false y rule) htr
      ((PLift) false).incl ((PLift) false).incl_iso u hu.1
      (Detectors.PaddingPresentations.readsL_of_eq hrd.1 hu.2.symm)
      (Detectors.PaddingPresentations.readsR_of_eq hrd.2 hu.2.symm) hu.2
      (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
        cellCarrierPass_pairAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw h_vv (RTX y) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂))

end Compare

end SymPlGH.Evaluation.Odd.Record
