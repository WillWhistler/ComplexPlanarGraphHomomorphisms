module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairVacua
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLaws
public import SymPlGH.Evaluation.Odd.Fine.ExtChainInl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The anchor laws of the vacuum lifts at the cell of the last pair of slots (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule of the word passages of a lift) for the lifts of `P_B B` with `B`
one letter and `P_B` the vacuum projection (the initial reader on the vacuum range, the padding and the
construction of the lift), at the two probes of the cell whose shores are kept last (Lemma 15.16 and Section 15), on
the chains of the cell with the projection letters (`cellExt`).

The chains of the cell on the words with the projection letters are the inl images of the chains of the cell
(`ChainData.ext`): their words are identified with the words of the chains by the unitaries `realIso`.

* `cellExtPadL`, `cellExtPadR`: the paddings of the two probes on the words with the projection letters, at the cuts of
  the shore hosts at `r₀` and `l₀`;
* `cellExtL_reduces`, `cellExtR_reduces`: the ordinary passages of these paddings through the words of the chains
  reduce to those of the paddings of the cell through the cell words (`ext_ordinaryPassage_reduces`);
* `cellExtL_mateUnitary`, `cellExtR_mateUnitary`: their genuine mates are unitary;
* `cellExtL_vacReads`, `cellExtR_vacReads`, `cellExtL_vacuumReadsOne`, `cellExtR_vacuumReadsOne`: the vacuum reads of
  the bent densities at the probes on `P_0` (`cell_vacReads`, `cell_vacReadsR` at the maps of the words of the chains
  through the identifications, `extPlain_actual`);
* `cellExtL_anchorLaw`, `cellExtR_anchorLaw`: **the anchor law of the word passages of a lift of either probe**, when
  both presentations of `Pⁿ` read its projection as a self-adjoint idempotent on which the bent densities are read
  (`anchorLaw_of_reads` at the paddings); the vacuum lifts and the total-zero pairs are instances;
* `cellVacE_false_eq`, `cellVacE_true_eq`, `cellVacLift_reads_false`, `cellVacLift_reads_true`: both presentations of
  `P¹` read the projection of the vacuum lift as `P_0` through the right unitor;
* `cellVacLift_anchorLaw`: **the anchor laws of the word passages of the vacuum lifts of the two probes at the cell**
  (`anchorLaw_of_reads`).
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
  (h_vv : V * Vᴴ = 1)

open scoped Notation.Pre Notation.actc Notation.rlc RNatCell.Notation.Corec Notation.ExtC RNatCell.Notation.h₀c
  RNatCell.Notation.Pc RNatCell.Notation.passc RNatCell.Notation.Bc_2 RNatCell.Notation.hostc RNatCell.Notation.hsdc
  RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.EActC_3 RNatCell.Notation.VacE Notation.Lifts_cellJ

/-! ### The left probe -/

/-- **The padding of the left probe of the cell on the words with the projection letters.** -/
abbrev cellExtPadL :=
  (Pre).toShores.extPadding O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base)
    false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)

/-- The identification of the padded words of the left chain with their images. -/
abbrev cellExtJL (T : List Bool) :=
  extPadJ O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D false)).base)
    ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) T

/-- **The ordinary passages of the left probe on the words with the projection letters reduce to those of the
padding of the cell through the cell words** (Lemma 15.16, the padding; Section 15). -/
theorem cellExtL_reduces (T : List Bool) :
    Detectors.CarrierReduces
      ((cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage ((ExtC).cablePassage ((ExtC).side false).letterPassage T)).map
      (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).map
      (Coord.dagger.adjoint (cellExtJL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ hw T)) :=
  ext_ordinaryPassage_reduces O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec)
    (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso
    (hostc).krange (hostc).hpA (hsdc) ((ExtC).side false).letterPassage (Corec).leftPassage
    (fun c => match c with
      | false => passageInl_twist (Corec).R
      | true => passageInl_twist (Corec).Rd) T

include h_vv in
/-- **The genuine mates of the ordinary passages of the left probe through the words of the chains are
unitary.** -/
theorem cellExtL_mateUnitary (T : List Bool) :
    Detectors.MateUnitary
      ((cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage ((ExtC).cablePassage ((ExtC).side false).letterPassage T)) :=
  Detectors.MateUnitary.of_reduces
    (cellExtL_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (Detectors.coord_adjoint_coiso (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec)
      (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso
      (hostc).krange (hostc).hpA (hsdc) T))
    (cellWire_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      T)

set_option maxHeartbeats 400000 in
include h_vv in
/-- **One letter passes the bent densities at the padding of the left probe on the words with the projection letters**
(Lemma 15.16, at the padded passage): for a supported actual map `f` of the words of the chains, the bent passage
passes the density of the bent state of `f⁺` literally on the vacuum range `P_0 D_L`, from the cell words through the
identifications (`cell_vacReads` at the image of `f`). -/
theorem cellExtL_vacReads (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T') (hf : f ∈ (EActC).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    Detectors.PaddingPresentations.bentMat (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw) (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
              conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
              positive conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f)))))
        (d.vacuumProj false *ᵥ x) := by
  have h := cell_vacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f)
    (Fine.pairOpenedAct_le _ (CellWord.rangeActual_padHom
      (extPlain_actual (actc) (Pre).toShores (rlc) (h₀c) (Corec) hf))) x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (cellExtJL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)
    (cellExtJL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T')
    (cellExtL_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellExtL_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (conj_mat_of_comm
      (ext_padMap O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) f)
      (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) T'))
    h

include h_vv in
/-- **The vacuum reads of the bent densities at the left probe** on `P_0 D_L` (Lemma 15.16, at the padded passage). -/
theorem cellExtL_vacuumReadsOne (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
      (Coord.ofMat (X := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw).toPaddingData.Xo)
        (Y := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw).toPaddingData.Xo) (d.vacuumProj false))
      (fun f => f ∈ (EActC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtL_vacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

open scoped RNatCell.Notation.PadL

include h_vv in
/-- **The anchor law of the word passages of a lift of the left probe at the cell** (Lemma 15.16 of (o)): when
both presentations of `Pⁿ` at the padding of the left probe read the projection of the lift as a self-adjoint
idempotent `Φ` on which the bent densities of the words of the chains are read, the word passages of the lift satisfy
the anchor rule (`anchorLaw_of_reads` with the commuting presentations of the padding and the unitary genuine mates
`cellExtL_mateUnitary`). -/
theorem cellExtL_anchorLaw (X : Detectors.TotalZeroLift ((ExtC).side false))
    {Φ : (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) X.n).Xo ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) X.n).Xo}
    (hΦ : Coord.dagger.adjoint Φ = Φ) (hΦ2 : Φ ≫ Φ = Φ)
    (hL : (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) X.n).ReadsL X.proj Φ)
    (hR : (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) X.n).ReadsR X.proj Φ)
    (hvac : Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) X.n)
      (fun T => ((ExtC).side false).powerThrough ((ExtC).cablePassage ((ExtC).side false).letterPassage T) X.n) Φ
      (fun f => f ∈ (EActC).actual)) :
    AnchorLaw X.wordPassage :=
  Detectors.PaddingPresentations.anchorLaw_of_reads (s := (ExtC).side false) (PadL) X
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
    (cellExtL_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    hΦ hΦ2 hL hR hvac

/-- **The vacuum of the left probe on the words with the projection letters is the descent of the cut of the vacuum
`P_0` of `D_L`.** -/
theorem cellVacE_false_eq :
    (VacE) false = (InducedCategory.homMk (((Pre).toShores.sh false).S.X.descend
      (carrierCut O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) (hostc).k
        (M.leftVacuum d).hom)) :
        @Quiver.Hom (ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read)) _
          (.letter (Sum.inl (.P false))) (.letter (Sum.inl (.P false)))) := by
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ cellProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- **The vacuum of the left probe as a coordinate projection** of the padded coordinates of `P¹`. -/
abbrev cellVacΦL : (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  (ρ_ _).hom ≫ Coord.ofMat (X := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw).toPaddingData.Xo)
    (Y := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo) (d.vacuumProj false) ≫ (ρ_ _).inv

/-- **Both presentations of `P¹` read the projection of the vacuum lift of the left probe as the vacuum.** -/
theorem cellVacLift_reads_false :
    (Detectors.PaddingPresentations.power ((ExtC).side false)
        (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((Lifts) false).n).ReadsL ((Lifts) false).proj
      (cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side false)
        (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((Lifts) false).n).ReadsR ((Lifts) false).proj
      (cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := (cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw false).trans (congrArg (fun f => f ▷ 𝟙_ _) (cellVacE_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
  have hg := M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
    pLv (M.outerFamily.sort_slotAt true r₀)
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_power_one (s := (ExtC).side false)
        ((Pre).toShores.extPadding_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
          (M.leftVacuum d).hom hg)),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_power_one (s := (ExtC).side false)
        ((Pre).toShores.extPadding_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
          (M.leftVacuum d).hom hg))⟩

include h_vv in
/-- **The anchor law of the word passages of the vacuum lift of the left probe at the cell** (Lemma 15.16 of (o)).
-/
theorem cellVacLift_anchorLaw_false (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((Lifts) false).wordPassage :=
  cellExtL_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    ((Lifts) false)
    (Φ := cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian false).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem false).eq))
    (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).1
    (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).2
    (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side false)
      (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
      (cellExtL_vacuumReadsOne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw h_vv lxfer))

/-! ### The mirror probe -/

/-- **The padding of the mirror probe of the cell on the words with the projection letters.** -/
abbrev cellExtPadR :=
  (Pre).toShores.extPadding O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base)
    true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)

/-- The identification of the padded words of the mirror chain with their images. -/
abbrev cellExtJR (T : List Bool) :=
  extPadJ O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D true)).base)
    ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) T

/-- **The ordinary passages of the mirror probe on the words with the projection letters reduce to those of the
padding of the mirror shore of the cell through the cell words.** -/
theorem cellExtR_reduces (T : List Bool) :
    Detectors.CarrierReduces
      ((cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage ((ExtC).cablePassage ((ExtC).side true).letterPassage T)).map
      (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).map
      (Coord.dagger.adjoint (cellExtJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ hw T)) :=
  ext_ordinaryPassage_reduces O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec)
    (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso
    (hostR).krange (hostR).hpA (hsdR) ((ExtC).side true).letterPassage (Corec).rightPassage
    (fun c => match c with
      | false => passageInl_twist (Corec).S
      | true => passageInl_twist (Corec).Sd) T

include h_vv in
/-- **The genuine mates of the ordinary passages of the mirror probe through the words of the chains are
unitary.** -/
theorem cellExtR_mateUnitary (T : List Bool) :
    Detectors.MateUnitary
      ((cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage ((ExtC).cablePassage ((ExtC).side true).letterPassage T)) :=
  Detectors.MateUnitary.of_reduces
    (cellExtR_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (Detectors.coord_adjoint_coiso (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec)
      (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso
      (hostR).krange (hostR).hpA (hsdR) T))
    (cellWireR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv T)

set_option maxHeartbeats 400000 in
include h_vv in
/-- **One letter passes the bent densities at the padding of the mirror probe on the words with the projection
letters** on the vacuum range `P_0 D_R` (`cell_vacReadsR` at the image of `f`). -/
theorem cellExtR_vacReads (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T') (hf : f ∈ (EActC).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    Detectors.PaddingPresentations.bentMat (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw) (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj true *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
              conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
              positive conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f)))))
        (d.vacuumProj true *ᵥ x) := by
  have h := cell_vacReadsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f)
    (Fine.pairOpenedAct_le _ (CellWordR.rangeActual_padHom
      (extPlain_actual (actc) (Pre).toShores (rlc) (h₀c) (Corec) hf))) x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (cellExtJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)
    (cellExtJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T')
    (cellExtR_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellExtR_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (conj_mat_of_comm
      (ext_padMap O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) f)
      (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) T'))
    h

include h_vv in
/-- **The vacuum reads of the bent densities at the mirror probe** on `P_0 D_R`. -/
theorem cellExtR_vacuumReadsOne (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
      (Coord.ofMat (X := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw).toPaddingData.Xo)
        (Y := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw).toPaddingData.Xo) (d.vacuumProj true))
      (fun f => f ∈ (EActC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtR_vacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

open scoped RNatCell.Notation.PadR

include h_vv in
/-- **The anchor law of the word passages of a lift of the mirror probe at the cell** (Lemma 15.16 of (o), the
mirror statement of `cellExtL_anchorLaw`). -/
theorem cellExtR_anchorLaw (X : Detectors.TotalZeroLift ((ExtC).side true))
    {Φ : (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) X.n).Xo ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) X.n).Xo}
    (hΦ : Coord.dagger.adjoint Φ = Φ) (hΦ2 : Φ ≫ Φ = Φ)
    (hL : (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) X.n).ReadsL X.proj Φ)
    (hR : (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) X.n).ReadsR X.proj Φ)
    (hvac : Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) X.n)
      (fun T => ((ExtC).side true).powerThrough ((ExtC).cablePassage ((ExtC).side true).letterPassage T) X.n) Φ
      (fun f => f ∈ (EActC).actual)) :
    AnchorLaw X.wordPassage :=
  Detectors.PaddingPresentations.anchorLaw_of_reads (s := (ExtC).side true) (PadR) X
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
    (cellExtR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    hΦ hΦ2 hL hR hvac

/-- **The vacuum of the mirror probe on the words with the projection letters is the descent of the cut of the vacuum
`P_0` of `D_R`.** -/
theorem cellVacE_true_eq :
    (VacE) true = (InducedCategory.homMk (((Pre).toShores.sh true).S.X.descend
      (carrierCut O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base) (hostR).k
        (M.rightVacuum d).hom)) :
        @Quiver.Hom (ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read)) _
          (.letter (Sum.inl (.P true))) (.letter (Sum.inl (.P true)))) := by
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ cellProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- **The vacuum of the mirror probe as a coordinate projection** of the padded coordinates of `P¹`. -/
abbrev cellVacΦR : (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  (ρ_ _).hom ≫ Coord.ofMat (X := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw).toPaddingData.Xo)
    (Y := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).toPaddingData.Xo) (d.vacuumProj true) ≫ (ρ_ _).inv

/-- **Both presentations of `P¹` read the projection of the vacuum lift of the mirror probe as the vacuum.** -/
theorem cellVacLift_reads_true :
    (Detectors.PaddingPresentations.power ((ExtC).side true)
        (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((Lifts) true).n).ReadsL ((Lifts) true).proj
      (cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side true)
        (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((Lifts) true).n).ReadsR ((Lifts) true).proj
      (cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := (cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw true).trans (congrArg (fun f => f ▷ 𝟙_ _) (cellVacE_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
  have hg := M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1
    pRv (M.outerFamily.sort_slotAt false l₀)
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_power_one (s := (ExtC).side true)
        ((Pre).toShores.extPadding_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
          (M.rightVacuum d).hom hg)),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_power_one (s := (ExtC).side true)
        ((Pre).toShores.extPadding_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
          (M.rightVacuum d).hom hg))⟩

include h_vv in
/-- **The anchor law of the word passages of the vacuum lift of the mirror probe at the cell** (Lemma 15.16 of
(o), the mirror statement). -/
theorem cellVacLift_anchorLaw_true (lxfer : LocalToFine D period M.X hl hr) :
    AnchorLaw ((Lifts) true).wordPassage :=
  cellExtR_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    ((Lifts) true)
    (Φ := cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian true).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem true).eq))
    (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).1
    (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).2
    (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side true)
      (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
      (cellExtR_vacuumReadsOne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw h_vv lxfer))

include h_vv in
/-- **The anchor laws of the word passages of the vacuum lifts of the two probes at the cell**
(Lemmas 15.16 and 15.17): `vacLaw` of the cell of the last pair of slots. -/
theorem cellVacLift_anchorLaw (lxfer : LocalToFine D period M.X hl hr) :
    ∀ x, AnchorLaw ((Lifts) x).wordPassage
  | false => cellVacLift_anchorLaw_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer
  | true => cellVacLift_anchorLaw_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record
