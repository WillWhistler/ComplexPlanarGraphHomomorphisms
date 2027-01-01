module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacReads
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamLetterReads
public import SymPlGH.Evaluation.Odd.Detectors.LiftAnchor
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The anchor laws of the one-letter vacuum lifts at every shore of the family (Lemma 15.16)

Lemma 15.16 (the anchor rule of the word passages of a lift) for the lift of `P_B B` with `B`
one letter and `P_B` the vacuum projection, with its proof (the initial reader: for `d` in the vacuum range `P_0 D`,
`R(d ⊗ p_t) = p_t ⊗ d`, so the vacuum passes literally), at
every shore of the family; Lemma 15.16 (the vacua of the two probes); Lemma 13.27 (the slot
exchange carrying a shore to the shore of the cell).

At a full corner (`V Vᴴ = 1`):

* `famVacE_inl`, `famVacE_inr`: the vacuum of the probe of a shore on the words with the projection letters is the
  descent of the cut of the vacuum `P_0` of the fine strand;
* `famVacLift_readsL_inl`, `famVacLift_readsR_inl` and the same at the mirror shores: **both presentations of `P¹`
  read the projection of the vacuum lift as `P_0`** through the right unitor (`Shores.extPadding_readsL`,
  `readsL_power_one`);
* `famLeft_vacReads`, `famRight_vacReads`: **one letter passes the bent densities at the padding of a shore** on the
  vacuum range, from the cell (`cell_vacReads`, `cell_vacReadsR`) along the twisted unitaries of the padded words;
* `famLeft_vacuumReadsOne`, `famRight_vacuumReadsOne`: the vacuum reads of the bent densities at the probe of a shore
  on `P_0` (`vacuumReads_of_mulVec`, with `famLeft_cellActual`, `famRight_cellActual`);
* `famVacLift_anchorLaw_inl`, `famVacLift_anchorLaw_inr`, `famVacLift_anchorLaw`: **the anchor laws of the word
  passages of the one-letter vacuum lifts at every shore** (`anchorLaw_of_reads` with `vacuumReads_power_one`).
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
open SymPlGH.Evaluation.Odd.Detectors (stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Alpha (AnchorLaw)
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' vecOf)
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

local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "rlf" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext Notation.Sides Notation.VacLift Notation.VacE

/-! ### The left shores -/

section Left

variable (j : Fin (M.outerFamily.slotCount O.sort true))

/-- **The vacuum of the probe of a left shore on the words with the projection letters is the descent of the cut of
the vacuum `P_0` of `D_L`.** -/
theorem famVacE_inl :
    (VacE) (.inl j) = (InducedCategory.homMk (((Fm).toShores.sh (.inl j)).S.X.descend
      (carrierCut O.res hV hp ((Cut) (.inl j)) ((CutPass) (.inl j)) ((Cutι) (.inl j)) (M.leftVacuum d).hom)) :
        @Quiver.Hom (ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)) _
          (.letter (Sum.inl (.P (.inl j)))) (.letter (Sum.inl (.P (.inl j))))) := by
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ famProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl j) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- **The vacuum of a left shore as a coordinate projection** of the padded coordinates of `P¹`: `P_0` of `D_L` read
through the right unitor. -/
abbrev famVacΦL : ((Pad) (.inl j)).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶
    ((Pad) (.inl j)).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  (ρ_ _).hom ≫ Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
    (d.vacuumProj false) ≫ (ρ_ _).inv

/-- **The left presentations of `P¹` read the projection of the vacuum lift as the vacuum** at a left shore. -/
theorem famVacLift_readsL_inl :
    (Detectors.PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) ((VacLift) (.inl j)).n).ReadsL
      ((VacLift) (.inl j)).proj
      (famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j) :=
  Detectors.PaddingPresentations.readsL_congr
    ((famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl j)).trans
      (congrArg (fun f => f ▷ 𝟙_ _) (famVacE_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots hw c₀ j)))
    (Detectors.PaddingPresentations.readsL_power_one (s := (Sides) (.inl j)) (Pr := (Pad) (.inl j))
      ((Fm).toShores.extPadding_readsL O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
        ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) (M.leftVacuum d).hom
        (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true j))))

/-- **The right presentations of `P¹` read the projection of the vacuum lift as the vacuum** at a left shore. -/
theorem famVacLift_readsR_inl :
    (Detectors.PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) ((VacLift) (.inl j)).n).ReadsR
      ((VacLift) (.inl j)).proj
      (famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j) :=
  Detectors.PaddingPresentations.readsR_congr
    ((famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl j)).trans
      (congrArg (fun f => f ▷ 𝟙_ _) (famVacE_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots hw c₀ j)))
    (Detectors.PaddingPresentations.readsR_power_one (s := (Sides) (.inl j)) (Pr := (Pad) (.inl j))
      ((Fm).toShores.extPadding_readsR O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
        ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) (M.leftVacuum d).hom
        (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true j))))

set_option maxHeartbeats 300000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **One letter passes the bent densities at the padding of a left shore of the family** (Lemma 15.16, at
(2); Lemma 13.27): for words `T`, `T'` in the wire and a map `f` whose transport to the cell is actual over the whole
bank, the bent passage of the ordinary passages (2) of the padding at `j` passes the density of the bent state of `f⁺`
literally on the vacuum range `P_0 D_L` of the fine strand. -/
theorem famLeft_vacReads (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint
        (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          T).padRange.j ≫
      CellWord.padHom
        (W := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T)
        (W' := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T')
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
          (cellSwap M O r₀ j) f) ≫
      (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T').padRange.j) ∈
      (Fine.frameAct O.res hV hp
        (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
        (Fine.passesCarrier_word O.res hV hp _
          (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR))
        (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
          xfer C positive conj keep roots finite O.sort)).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    Detectors.PaddingPresentations.bentMat ((Pad) (.inl j))
        (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))
            (star (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))
          (star (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f)))))
        (d.vacuumProj false *ᵥ x) := by
  have h := cell_vacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv) hf x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame ((Pad) (.inl j))
    (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T)
    (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T')
    (famLeft_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T)
    (famLeft_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T')
    (conj_mat_of_comm
      (famLeft_padMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
        f)
      (famPadJ_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
        T'))
    h

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The vacuum reads of the bent densities at the probe of a left shore** (Lemma 15.16, at the padded passage): for
the supported actual maps of the words in the wire, the bent passage passes the density of the bent state of the
padded map on the vacuum range `P_0 D_L`. -/
theorem famLeft_vacuumReadsOne (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads ((Pad) (.inl j))
      (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
      (Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
        (d.vacuumProj false))
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
        (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec ((Pad) (.inl j))
    (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => famLeft_vacReads M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ j lxfer f
      (famLeft_cellActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ j f hf) x)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor law of the word passages of the vacuum lift at a left shore of the family** (Lemma 15.16 of (o),
with `B` one letter and `P_B` the vacuum projection): `anchorLaw_of_reads` with the readings of the vacuum, the
unitary genuine mates of the ordinary passages, and the vacuum reads at `P¹`. -/
theorem famVacLift_anchorLaw_inl (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((VacLift) (.inl j)).wordPassage :=
  Detectors.PaddingPresentations.anchorLaw_of_reads (s := (Sides) (.inl j)) ((Pad) (.inl j)) ((VacLift) (.inl j))
    (famLeft_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (famLeft_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ j)
    (Φ := famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian false).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem false).eq))
    (famVacLift_readsL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famVacLift_readsR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (Detectors.PaddingPresentations.vacuumReads_power_one ((Sides) (.inl j)) ((Pad) (.inl j))
      (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
      (famLeft_vacuumReadsOne M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv c₀ j lxfer))

end Left

/-! ### The mirror shores -/

section Mirror

variable (l : Fin (M.outerFamily.slotCount O.sort false))

/-- **The vacuum of the probe of a mirror shore on the words with the projection letters is the descent of the cut of
the vacuum `P_0` of `D_R`.** -/
theorem famVacE_inr :
    (VacE) (.inr l) = (InducedCategory.homMk (((Fm).toShores.sh (.inr l)).S.X.descend
      (carrierCut O.res hV hp ((Cut) (.inr l)) ((CutPass) (.inr l)) ((Cutι) (.inr l)) (M.rightVacuum d).hom)) :
        @Quiver.Hom (ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)) _
          (.letter (Sum.inl (.P (.inr l)))) (.letter (Sum.inl (.P (.inr l))))) := by
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ famProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- **The vacuum of a mirror shore as a coordinate projection** of the padded coordinates of `P¹`: `P_0` of `D_R`
read through the right unitor. -/
abbrev famVacΦR : ((Pad) (.inr l)).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶
    ((Pad) (.inr l)).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  (ρ_ _).hom ≫ Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
    (d.vacuumProj true) ≫ (ρ_ _).inv

/-- **The left presentations of `P¹` read the projection of the vacuum lift as the vacuum** at a mirror shore. -/
theorem famVacLift_readsL_inr :
    (Detectors.PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) ((VacLift) (.inr l)).n).ReadsL
      ((VacLift) (.inr l)).proj
      (famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l) :=
  Detectors.PaddingPresentations.readsL_congr
    ((famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l)).trans
      (congrArg (fun f => f ▷ 𝟙_ _) (famVacE_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots hw c₀ l)))
    (Detectors.PaddingPresentations.readsL_power_one (s := (Sides) (.inr l)) (Pr := (Pad) (.inr l))
      ((Fm).toShores.extPadding_readsL O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
        ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) (M.rightVacuum d).hom
        (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false l))))

/-- **The right presentations of `P¹` read the projection of the vacuum lift as the vacuum** at a mirror shore. -/
theorem famVacLift_readsR_inr :
    (Detectors.PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) ((VacLift) (.inr l)).n).ReadsR
      ((VacLift) (.inr l)).proj
      (famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l) :=
  Detectors.PaddingPresentations.readsR_congr
    ((famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l)).trans
      (congrArg (fun f => f ▷ 𝟙_ _) (famVacE_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots hw c₀ l)))
    (Detectors.PaddingPresentations.readsR_power_one (s := (Sides) (.inr l)) (Pr := (Pad) (.inr l))
      ((Fm).toShores.extPadding_readsR O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
        ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) (M.rightVacuum d).hom
        (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false l))))

set_option maxHeartbeats 300000 in
include l₀ hl₀ r₀ hr₀ h_vv in
/-- **One letter passes the bent densities at the padding of a mirror shore of the family** (Lemma 15.16, at
(2); Lemma 13.27; the mirror statement): the bent passage of the ordinary passages (2) of the padding at `l` passes the
density of the bent state of `f⁺` literally on the vacuum range `P_0 D_R` of the fine strand. -/
theorem famRight_vacReads (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint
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
        T').padRange.j) ∈
      (Fine.frameAct O.res hV hp
        (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
        (Fine.passesCarrier_word O.res hV hp _
          (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR))
        (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
          xfer C positive conj keep roots finite O.sort)).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    Detectors.PaddingPresentations.bentMat ((Pad) (.inr l))
        (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj true *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))
            (star (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))
          (star (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f)))))
        (d.vacuumProj true *ᵥ x) := by
  have h := cell_vacReadsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv) hf x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame ((Pad) (.inr l))
    (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T)
    (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T')
    (famRight_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T)
    (famRight_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T')
    (conj_mat_of_comm
      (famRight_padMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
        f)
      (famPadJR_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
        T'))
    h

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The vacuum reads of the bent densities at the probe of a mirror shore** (Lemma 15.16, at the padded passage; the
mirror statement): on the vacuum range `P_0 D_R`. -/
theorem famRight_vacuumReadsOne (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads ((Pad) (.inr l))
      (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
      (Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
        (d.vacuumProj true))
      (fun f => f ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
        (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec ((Pad) (.inr l))
    (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => famRight_vacReads M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ l lxfer f
      (famRight_cellActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ l f hf) x)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor law of the word passages of the vacuum lift at a mirror shore of the family** (Lemma 15.16 of
(o), the mirror statement, with `B` one letter and `P_B` the vacuum projection). -/
theorem famVacLift_anchorLaw_inr (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((VacLift) (.inr l)).wordPassage :=
  Detectors.PaddingPresentations.anchorLaw_of_reads (s := (Sides) (.inr l)) ((Pad) (.inr l)) ((VacLift) (.inr l))
    (famRight_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (famRight_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ l)
    (Φ := famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian true).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem true).eq))
    (famVacLift_readsL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famVacLift_readsR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (Detectors.PaddingPresentations.vacuumReads_power_one ((Sides) (.inr l)) ((Pad) (.inr l))
      (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
      (famRight_vacuumReadsOne M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv c₀ l lxfer))

end Mirror

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor laws of the word passages of the one-letter vacuum lifts at every shore of the family** (Lemma 15.16):
at the left shores on the vacuum `P_0` of `D_L`, at the mirror shores on the vacuum `P_0` of `D_R`. -/
theorem famVacLift_anchorLaw (lxfer : LocalToFine D period M.X hl hr) :
    ∀ k, AnchorLaw ((VacLift) k).wordPassage
  | .inl j => famVacLift_anchorLaw_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ j lxfer
  | .inr l => famVacLift_anchorLaw_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ l lxfer

end SymPlGH.Evaluation.Odd.Record
