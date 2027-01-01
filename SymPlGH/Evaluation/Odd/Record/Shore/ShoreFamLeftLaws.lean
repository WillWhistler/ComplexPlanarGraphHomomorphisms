module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftActual
public import SymPlGH.Evaluation.Odd.Detectors.PowerMates
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The anchor laws of the total-zero lifts at the left shores of the family (Lemma 15.16)

Lemma 15.16 (the anchor rule of the word passages of a lift; in its proof the
padded densities pass the padded passages literally), at the left
shores of the family; Lemma 13.27 (the slot exchange carrying a left shore to the left shore of the cell).

At a full corner (`V Vᴴ = 1`), for the left shore at the slot `j` of sort `true`:

* `cellWire_mateUnitary`, `famLeft_mateUnitary`: the genuine mates of the ordinary passages of the padding of the
  cell and of the padding at `j` through the words in the wire are unitary (`MateUnitary.of_blocks` at `c^A`,
  `MateUnitary.of_reduces` along the restricted frame coordinates and along the twisted unitary of the padded word);
* `famLeft_presCommute`: the left and the right padded presentations of the probe letter at `j` commute;
* `famLeft_vacuumReads`: **the vacuum reads of the bent densities of `P²` on the total-zero pair** at the padding at
  `j` (`vacuumReads_power_two_of_mulVec`, from `famLeft_pairReads` at the transports of the supported actual maps,
  `famLeft_cellActual`);
* `famLift_densityPasses_inl`: **the padded densities of the total-zero lift at the left shore pass literally**
  (`lift_densityPasses_of_vacuum` with the padded duality of the lift);
* `famLift_anchorLaw_inl`: **the anchor law of the word passages of the total-zero lift at the left shore**
  (`anchorLaw_of_paddedDensity`).
-/

@[expose] public section

noncomputable section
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

local notation "Padc" =>
  cellPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

set_option maxHeartbeats 1600000 in
/-- **The genuine mate of the ordinary passage of the cell padding through the cell word of a word in the wire is
unitary** (Lemma 13.4): the passage reduces along a coisometry, the restricted frame coordinates, to `c^A`, whose
blocks are checkerboard projections. -/
theorem cellWire_mateUnitary (T : List Bool) :
    Detectors.MateUnitary
      (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T) :=
  Detectors.MateUnitary.of_reduces
    ((cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      T).cA_reduces h_vv)
    (Detectors.coord_adjoint_coiso (Detectors.coord_ofMat_iso (restrictFrame_isometry _
      (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T).range)))
    (Detectors.MateUnitary.of_blocks
      ((cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T).cA_blocks h_vv))

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext Notation.Sides

set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

variable (j : Fin (M.outerFamily.slotCount O.sort true))

set_option maxHeartbeats 1600000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The genuine mate of the ordinary passage of the padding at `j` through a word in the wire is unitary**: the
passage reduces along the twisted unitary of the padded word to that of the padding of the cell. -/
theorem famLeft_mateUnitary (T : List Bool) :
    Detectors.MateUnitary (((Pad) (.inl j)).toPaddingData.ordinaryPassage
      ((Ext).cablePassage ((Sides) (.inl j)).letterPassage T)) :=
  Detectors.MateUnitary.of_reduces
    (famLeft_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T)
    (Detectors.coord_adjoint_coiso
      (famPadJ_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T))
    (cellWire_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv T)

/-- **The left and the right padded presentations of the probe letter of a left shore commute.** -/
theorem famLeft_presCommute :
    Detectors.PaddingPresentations.PresCommute ((Pad) (.inl j)) ((Pad) (.inl j)) :=
  (Fm).toShores.extPadding_presCommute O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
    ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))

set_option maxHeartbeats 1600000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The vacuum reads of the bent densities of `P²` on the total-zero pair at the padding of a left shore**
(Lemma 15.16 at the padded passage): for the supported actual maps of the words in the wire, the cable of two letters
of the bent passage passes the density of the bent state of the padded map on the range of `P_DD`, read on `P (P 𝟙)`. -/
theorem famLeft_vacuumReads (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) 2)
      (fun T => ((Sides) (.inl j)).powerThrough ((Ext).cablePassage ((Sides) (.inl j)).letterPassage T) 2)
      ((((Pad) (.inl j)).toPaddingData.Xo ◁ (ρ_ ((Pad) (.inl j)).toPaddingData.Xo).hom) ≫
        Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo ⊗ ((Pad) (.inl j)).toPaddingData.Xo)
          (Y := ((Pad) (.inl j)).toPaddingData.Xo ⊗ ((Pad) (.inl j)).toPaddingData.Xo) (d.totalZeroPair false) ≫
        (((Pad) (.inl j)).toPaddingData.Xo ◁ (ρ_ ((Pad) (.inl j)).toPaddingData.Xo).inv))
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
        (fun a =>
          (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((Sides) (.inl j)) ((Pad) (.inl j))
    (famLeft_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
    (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => famLeft_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ j lxfer d f
      (famLeft_cellActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ j f hf) x)

set_option hygiene false in
local notation "LiftReadL" =>
  Detectors.PaddingData.toPaddedReading
    (Detectors.PaddingPresentations.toPaddingData
      (Detectors.PaddingPresentations.lift (s := (Sides) (.inl j)) ((Pad) (.inl j)) ((Lift) (.inl j))
        (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famLift_hL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
        (famLift_hR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)))
    (Ext).wordObj ((Lift) (.inl j)).wordPassage

set_option maxHeartbeats 400000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The padded densities of the total-zero lift at a left shore of the family pass literally** (Lemma 15.16,
Step 3): the padded presentations of the lift (`PaddingPresentations.lift` at `famU`), the unitary genuine mates
of its ordinary passages and the vacuum reads on the total-zero pair give a padded duality under which the padded
densities of the supported actual maps pass the padded passages literally. -/
theorem famLift_densityPasses_inl (lxfer : LocalToFine D period M.X hl hr) :
    ∃ E : (LiftReadL).PaddedDuality, (LiftReadL).DensityPasses E
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
        (fun a =>
          (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)).actual) := by
  have hm := Detectors.PaddingPresentations.lift_mate_unitary (s := (Sides) (.inl j)) ((Pad) (.inl j))
    ((Lift) (.inl j))
    (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (famLift_hL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famLift_hR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famLeft_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (famLeft_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ j)
  exact ⟨_, Detectors.PaddingPresentations.lift_densityPasses_of_vacuum (s := (Sides) (.inl j)) ((Pad) (.inl j))
      ((Lift) (.inl j))
      (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
      (famLift_hL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (famLift_hR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (fun T => (hm T).1) (fun T => (hm T).2)
      (Detectors.coord_comp_proj (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)))
      (famLeft_vacuumReads M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ j lxfer)⟩

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor law of the word passages of the total-zero lift at a left shore of the family** (Lemma 15.16 of
(o)), from the padded densities (`famLift_densityPasses_inl`). -/
theorem famLift_anchorLaw_inl (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((Lift) (.inl j)).wordPassage :=
  (famLift_densityPasses_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv c₀ j lxfer).elim
    fun _ h => Detectors.anchorLaw_of_paddedDensity _ _ h

end SymPlGH.Evaluation.Odd.Record
