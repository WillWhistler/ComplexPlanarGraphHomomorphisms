module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightPairs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The anchor laws of the total-zero lifts at every shore of the family (Lemma 15.16)

Lemma 15.16 (the anchor rule of the word passages of a lift; in its proof the mirror
statements hold for the right chain) at the mirror shores of the family, on the conjugate total-zero pair
`P̄_DD = ∑ₓ P_x ⊗ P_xᵀ` of the fine strand `D_R`; Lemma 13.27 (the slot exchange carrying a mirror shore to the
mirror shore of the cell).

At a full corner (`V Vᴴ = 1`), for the mirror shore at the slot `l` of sort `false`:

* `famRight_cellActual`: the padded transport of `τ f` to the mirror shore of the cell is actual over the whole bank,
  for every supported actual map `f` of the family;
* `cellWireR_mateUnitary`, `famRight_mateUnitary`: the genuine mates of the ordinary passages of the padding of the
  mirror shore of the cell and of the padding at `l` through the words in the wire are unitary;
* `famRight_presCommute`: the left and the right padded presentations of the probe letter at `l` commute;
* `famRight_vacuumReads`: **the vacuum reads of the bent densities of `P²` on the conjugate total-zero pair** at the
  padding at `l`;
* `famLift_densityPasses_inr`: **the padded densities of the total-zero lift at the mirror shore pass literally**;
* `famLift_anchorLaw_inr`: **the anchor law of the word passages of the total-zero lift at the mirror shore**;
* `famLift_anchorLaw`: **the anchor laws of the word passages of the total-zero lifts at every shore of the family**.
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

set_option quotPrecheck false in
local notation "Shc" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores

local notation "Corec" =>
  cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

local notation "rlc" =>
  cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

local notation "rlf" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

local notation "Pc" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))

local notation "passc" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)

local notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort

local notation "fullc" => Fine.frameAct O.res hV hp (Pc) (passc) (Bc)

local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

set_option maxHeartbeats 1600000 in
/-- **The genuine mate of the ordinary passage of the padding of the mirror shore of the cell through the cell word of
a word in the wire is unitary** (Lemma 13.4): the passage reduces along a coisometry, the restricted frame coordinates,
to `c^A`, whose blocks are checkerboard projections. -/
theorem cellWireR_mateUnitary (T : List Bool) :
    Detectors.MateUnitary
      (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T) :=
  Detectors.MateUnitary.of_reduces
    ((cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      T).cA_reduces h_vv)
    (Detectors.coord_adjoint_coiso (Detectors.coord_ofMat_iso (restrictFrame_isometry _
      (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T).range)))
    (Detectors.MateUnitary.of_blocks
      ((cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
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

variable (l : Fin (M.outerFamily.slotCount O.sort false))

set_option maxHeartbeats 1600000 in
/-- **The padded transport to the mirror shore of the cell of a supported actual map of the family is actual over the
whole bank**: the premise `hf` of `cell_pairReadsRConj` at the transport `τ f`. -/
theorem famRight_cellActual {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : f ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) :
    baseHom (BimCat.bimMonoidalDagger.adjoint
        (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          T).padRange.j ≫
      CellWordR.padHom
        (W := cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T)
        (W' := cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T')
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
          (cellSwapR M O l₀ l) f) ≫
      (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T').padRange.j) ∈ (fullc).actual :=
  RangeActual.whiskerRight (RangeActual.whiskerLeft
      (rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots (rlc (.M true)))
      (rX := rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (wordRange (Shc).read (rlc) ((Corec).wordObj T)))
      (rY := rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (wordRange (Shc).read (rlc) ((Corec).wordObj T')))
      (famWire_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwapR M O l₀ l) f hf))
    (rangeLetterFull M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots (rlc (.Md true)))

set_option maxHeartbeats 1600000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The genuine mate of the ordinary passage of the padding at `l` through a word in the wire is unitary**: the
passage reduces along the twisted unitary of the padded word to that of the padding of the mirror shore of the
cell. -/
theorem famRight_mateUnitary (T : List Bool) :
    Detectors.MateUnitary (((Pad) (.inr l)).toPaddingData.ordinaryPassage
      ((Ext).cablePassage ((Sides) (.inr l)).letterPassage T)) :=
  Detectors.MateUnitary.of_reduces
    (famRight_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      l T)
    (Detectors.coord_adjoint_coiso
      (famPadJR_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
        T))
    (cellWireR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv T)

/-- **The left and the right padded presentations of the probe letter of a mirror shore commute.** -/
theorem famRight_presCommute :
    Detectors.PaddingPresentations.PresCommute ((Pad) (.inr l)) ((Pad) (.inr l)) :=
  (Fm).toShores.extPadding_presCommute O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
    ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))

set_option maxHeartbeats 1600000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The vacuum reads of the bent densities of `P²` on the conjugate total-zero pair at the padding of a mirror
shore** (Lemma 15.16 at the padded passage): for the supported actual maps of the words in the wire, the cable of two
letters of the bent passage passes the density of the bent state of the padded map on the range of `P̄_DD`, read on
`P (P 𝟙)`. -/
theorem famRight_vacuumReads (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) 2)
      (fun T => ((Sides) (.inr l)).powerThrough ((Ext).cablePassage ((Sides) (.inr l)).letterPassage T) 2)
      ((((Pad) (.inr l)).toPaddingData.Xo ◁ (ρ_ ((Pad) (.inr l)).toPaddingData.Xo).hom) ≫
        Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo ⊗ ((Pad) (.inr l)).toPaddingData.Xo)
          (Y := ((Pad) (.inr l)).toPaddingData.Xo ⊗ ((Pad) (.inr l)).toPaddingData.Xo)
          ((d.totalZeroPair true).map star) ≫
        (((Pad) (.inr l)).toPaddingData.Xo ◁ (ρ_ ((Pad) (.inr l)).toPaddingData.Xo).inv))
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
        (fun a =>
          (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((Sides) (.inr l)) ((Pad) (.inr l))
    (famRight_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
    (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => famRight_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ l lxfer d f
      (famRight_cellActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ l f hf) x)

set_option hygiene false in
local notation "LiftReadR" =>
  Detectors.PaddingData.toPaddedReading
    (Detectors.PaddingPresentations.toPaddingData
      (Detectors.PaddingPresentations.lift (s := (Sides) (.inr l)) ((Pad) (.inr l)) ((Lift) (.inr l))
        (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famLift_hL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
        (famLift_hR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)))
    (Ext).wordObj ((Lift) (.inr l)).wordPassage

set_option maxHeartbeats 400000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The padded densities of the total-zero lift at a mirror shore of the family pass literally** (Lemma 15.16,
Step 3): the padded presentations of the lift (`PaddingPresentations.lift` at `famU`), the unitary genuine mates
of its ordinary passages and the vacuum reads on the conjugate total-zero pair give a padded duality under which
the padded densities of the supported actual maps pass the padded passages literally. -/
theorem famLift_densityPasses_inr (lxfer : LocalToFine D period M.X hl hr) :
    ∃ E : (LiftReadR).PaddedDuality, (LiftReadR).DensityPasses E
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
        (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
        (fun a =>
          (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)).actual) := by
  have hm := Detectors.PaddingPresentations.lift_mate_unitary (s := (Sides) (.inr l)) ((Pad) (.inr l))
    ((Lift) (.inr l))
    (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (famLift_hL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famLift_hR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famRight_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (famRight_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ l)
  exact ⟨_, Detectors.PaddingPresentations.lift_densityPasses_of_vacuum (s := (Sides) (.inr l)) ((Pad) (.inr l))
      ((Lift) (.inr l))
      (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
      (famLift_hL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (famLift_hR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (fun T => (hm T).1) (fun T => (hm T).2)
      (Detectors.coord_comp_proj (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)))
      (famRight_vacuumReads M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ l lxfer)⟩

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor law of the word passages of the total-zero lift at a mirror shore of the family** (Lemma 15.16, proof
of (o)), from the padded densities (`famLift_densityPasses_inr`). -/
theorem famLift_anchorLaw_inr (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((Lift) (.inr l)).wordPassage :=
  (famLift_densityPasses_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv c₀ l lxfer).elim
    fun _ h => Detectors.anchorLaw_of_paddedDensity _ _ h

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor laws of the word passages of the total-zero lifts at every shore of the family** (Lemma 15.16):
at the left shores on the total-zero pair `P_DD` of `D_L`, at the mirror shores on the conjugate total-zero pair
`P̄_DD` of `D_R`. -/
theorem famLift_anchorLaw (lxfer : LocalToFine D period M.X hl hr) :
    ∀ k, AnchorLaw ((Lift) k).wordPassage
  | .inl j => famLift_anchorLaw_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ j lxfer
  | .inr l => famLift_anchorLaw_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ l lxfer

end SymPlGH.Evaluation.Odd.Record
