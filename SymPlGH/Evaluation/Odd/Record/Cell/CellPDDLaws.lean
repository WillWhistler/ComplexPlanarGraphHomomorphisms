module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairAgree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadsConj
public import SymPlGH.Evaluation.Odd.Record.PaddedExtComparePair
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The total-zero lifts at the cell of the last pair of slots: anchor laws and symmetric crossings

Lemma 15.16 (the anchor rule of the word passages of a lift; the initial
reader on the range of the total-zero pair; the padding; the construction of the lift; the total-zero
lifts of both chains generate a symmetric C*-tensor category: `c_(Y,X) c_(X,Y) = 1` for any two of its objects,
and the two passages agree on every total-zero word on `D`), at the total-zero lifts `P_DD` of the two probes of the
cell whose shores are kept last (Lemmas 15.16 and 15.17), on the chains of the cell
with the projection letters (`cellExt`).

* `cellExtL_pairReads`, `cellExtR_pairReads`: two letters pass the bent densities at the paddings of the two probes on
  the range of `P_DD` of `D_L` and of `P̄_DD` of `D_R` (`cell_pairReads`, `cell_pairReadsRConj` at the maps of the words
  of the chains through the identifications);
* `cellExtL_vacuumReadsTwo`, `cellExtR_vacuumReadsTwo`: the vacuum reads of the squares of the probes on these pairs
  (`vacuumReads_power_two_of_mulVec`);
* `cellPDDLift_anchorLaw`: **the anchor laws of the word passages of the total-zero lifts of the two probes**
  (`cellExtL_anchorLaw`, `cellExtR_anchorLaw` with the readings `cellPDDLift_reads_false`, `cellPDDLift_reads_true`);
* `cellPDDCompareL`, `cellPDDCompareR`: **(Section 15) on the squares of the probes at their
  total-zero lifts**: for every
  lift `y` of a family at the cell, the passage of the square of the probe through the realized `y` and the inverse of
  the passage of `y` through the realized square have equal compressions to the total-zero lift
  (`Shores.extPadding_compare_pair` with the comparisons `cellCarrierPass_pairAgree`,
  `cellCarrierPassR_pairAgreeConj` at the frame of the cell);
* `cellPDDLiftSymm`: **the crossings of the total-zero lifts at the cell are symmetric**, `c_(Y,X) c_(X,Y) = 1`
  (`liftSymm_of_powers`).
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

open scoped Notation.Pre Notation.Shc Notation.actc Notation.rlc RNatCell.Notation.Corec Notation.ExtC
  RNatCell.Notation.h₀c RNatCell.Notation.Pc RNatCell.Notation.passc RNatCell.Notation.hostc RNatCell.Notation.hsdc
  RNatCell.Notation.hostR RNatCell.Notation.hsdR RNatCell.Notation.hac RNatCell.Notation.hunitc RNatCell.Notation.hkc
  RNatCell.Notation.hacR RNatCell.Notation.hunitR RNatCell.Notation.hkR Notation.EDagC Notation.EActC_3 Notation.UReal_cellJ
  Notation.Real_cellJ Notation.Retr Notation.URet Notation.Hut_cellJ RNatCell.Notation.PadL RNatCell.Notation.PadR Notation.PLift
  RNatCell.Notation.ΦL RNatCell.Notation.ΦR

/-! ### The vacuum reads of the squares of the probes on the total-zero pairs -/

set_option maxHeartbeats 400000 in
include h_vv lxfer in
/-- **Two letters pass the bent densities at the padding of the left probe on the words with the projection letters**
(Lemma 15.16, at the padded passage): for a supported actual map `f` of the words of the chains, the cable of two
letters of the bent passage passes the density of the bent state of `f⁺` literally on the range of the total-zero pair
`P_DD` of `D_L`, from the cell words through the identifications (`cell_pairReads` at the image of `f`). -/
theorem cellExtL_pairReads {T T' : List Bool} (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T') (hf : f ∈ (EActC).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false ×
      FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    successiveCablePassage
        (Detectors.PaddingPresentations.bentMat (PadL)
          (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) T T')
        (Detectors.PaddingPresentations.bentMat (PadL)
          (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) T T') *ᵥ
        vtens (d.totalZeroPair false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (PadL).toPaddingData f))
            (star (stateCol (paddedBent (PadL).toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent (PadL).toPaddingData f))
          (star (stateCol (paddedBent (PadL).toPaddingData f)))))
        (d.totalZeroPair false *ᵥ x) := by
  have h := cell_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f)
    (Fine.pairOpenedAct_le _ (CellWord.rangeActual_padHom
      (extPlain_actual (actc) (Pre).toShores (rlc) (h₀c) (Corec) hf))) x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.pairReads_of_frame (PadL)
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

include h_vv lxfer in
/-- **The vacuum reads of the bent densities of `P²` at the left probe on the total-zero pair** (Lemma 15.16 at
(2)), read on `P (P 𝟙)` through the right unitor of the second letter. -/
theorem cellExtL_vacuumReadsTwo :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) 2)
      (fun T => ((ExtC).side false).powerThrough ((ExtC).cablePassage ((ExtC).side false).letterPassage T) 2) (ΦL)
      (fun f => f ∈ (EActC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((ExtC).side false) (PadL)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtL_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

set_option maxHeartbeats 400000 in
include h_vv lxfer in
/-- **Two letters pass the bent densities at the padding of the mirror probe on the words with the projection
letters** on the range of the conjugate total-zero pair `P̄_DD` of `D_R` (`cell_pairReadsRConj` at the image of `f`).
-/
theorem cellExtR_pairReads {T T' : List Bool} (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T') (hf : f ∈ (EActC).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true ×
      FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    successiveCablePassage
        (Detectors.PaddingPresentations.bentMat (PadR)
          (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) T T')
        (Detectors.PaddingPresentations.bentMat (PadR)
          (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) T T') *ᵥ
        vtens ((d.totalZeroPair true).map star *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (PadR).toPaddingData f))
            (star (stateCol (paddedBent (PadR).toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent (PadR).toPaddingData f))
          (star (stateCol (paddedBent (PadR).toPaddingData f)))))
        ((d.totalZeroPair true).map star *ᵥ x) := by
  have h := cell_pairReadsRConj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer d
    (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f)
    (Fine.pairOpenedAct_le _ (CellWordR.rangeActual_padHom
      (extPlain_actual (actc) (Pre).toShores (rlc) (h₀c) (Corec) hf))) x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.pairReads_of_frame (PadR)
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

include h_vv lxfer in
/-- **The vacuum reads of the bent densities of `P²` at the mirror probe on the conjugate total-zero pair**
(Lemma 15.16 at the padded passage). -/
theorem cellExtR_vacuumReadsTwo :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) 2)
      (fun T => ((ExtC).side true).powerThrough ((ExtC).cablePassage ((ExtC).side true).letterPassage T) 2) (ΦR)
      (fun f => f ∈ (EActC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((ExtC).side true) (PadR)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtR_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

/-! ### The anchor laws -/

include h_vv lxfer in
/-- **The anchor laws of the word passages of the total-zero lifts of the two probes at the cell** (Lemma 15.16 of
(o)): both presentations of `P²` read the projection of the lift as the total-zero pair, on which the bent densities
are read (`cellExtL_anchorLaw`, `cellExtR_anchorLaw`). -/
theorem cellPDDLift_anchorLaw : ∀ b, AnchorLaw ((PLift) b).wordPassage
  | false => cellExtL_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv ((PLift) false) (Φ := ΦL) (rightUnitorConj_adjoint (Coord.hom_ext (M.leftPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.leftPDD d).idem))
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtL_vacuumReadsTwo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw h_vv lxfer)
  | true => cellExtR_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv ((PLift) true) (Φ := ΦR) (rightUnitorConj_adjoint (Coord.hom_ext (M.rightPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.rightPDD d).idem))
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtR_vacuumReadsTwo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw h_vv lxfer)

/-- **A self-adjoint idempotent coordinate map is the range projection of a coordinate isometry**
(`exists_coord_isometry` at its matrix). -/
theorem coord_isometry_of_map {X : SymPlGH.Evaluation.Frames.Coord} {Φ : X ⟶ X} (hΦ : Coord.dagger.adjoint Φ = Φ)
    (hΦ2 : Φ ≫ Φ = Φ) :
    ∃ (Xo : SymPlGH.Evaluation.Frames.Coord) (u : Xo ⟶ X), u ≫ Coord.dagger.adjoint u = 𝟙 Xo ∧
      Coord.dagger.adjoint u ≫ u = Φ := by
  obtain ⟨Xo, u, h1, h2⟩ := Detectors.exists_coord_isometry (Coord.mat Φ) (congrArg Coord.mat hΦ)
    (congrArg Coord.mat hΦ2)
  exact ⟨Xo, u, h1, h2.trans (Coord.hom_ext rfl)⟩

/-! ### The squares of the probes at their total-zero lifts (Lemma 15.16) -/

section Compare

variable {Ξ : Type} {σ : Ξ → Bool} (X : ∀ x, Detectors.TotalZeroLift ((ExtC).side (σ x)))
  (fix : ∀ x, ((ExtC).side (σ x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (σ x)).unitPow (X x).n)
  (law : ∀ x, AnchorLaw (X x).wordPassage)

set_option hygiene false in
local notation "FamX" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet)
  fix (Hut) law
open scoped Notation.LstX Notation.RTX

include h_vv lxfer in
/-- **The square of the left probe at its total-zero lift** (Lemma 15.16 at the frame of the cell): for
a lift `y` of a family at the cell, the passage of `P ⊗ (P ⊗ 𝟙)` through the realized `y` and the inverse of the
passage of `y` through the realized square have equal compressions to the total-zero lift of the left probe. The
range projection of the realization of `y` passes the probe (`cellRuleL`); both passages are actual, natural for the
product and the unit of the probe and pass the state of `y` literally, so `Shores.extPadding_compare_pair` applies
with the readings of the lift (`cellPDDLift_reads_false`) and the comparison on `P_DD` at the frame
(`cellCarrierPass_pairAgree`). When the state of `y` vanishes, every two maps agree. -/
theorem cellPDDCompareL (y : Ξ) :
    (((PLift) false).incl ▷ (X y).range) ≫
        Detectors.Alpha.powerCross (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false ((PLift) false).n y ≫
        ((X y).range ◁ (EDagC).adjoint ((PLift) false).incl) =
      (((PLift) false).incl ▷ (X y).range) ≫
        Detectors.Alpha.powerInverse (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut) law y
          false ((PLift) false).n ≫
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
      (Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false y rule)
      (Detectors.Passage.inverse ((FamX).letters y (.inr (.inl false))))
      (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X false y)
      ((EActC).adjoint_mem (Detectors.Alpha.DetectorFamily.letters_actual (FamX) y (.inr (.inl false))))
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X false y rule))
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X false y rule))
      (Detectors.Alpha.inverse_rel_mul (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut) law
        y false)
      (Detectors.Alpha.inverse_rel_unit (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut)
        law y false)
      (LstX y) h0
      (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix (Hut)
        false y rule)
      (Detectors.Alpha.inverse_letters_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet)
        fix (Hut) law y (.inr (.inl false)))
      ((PLift) false).incl ((PLift) false).incl_iso u hu.1
      (Detectors.PaddingPresentations.readsL_of_eq hrd.1 hu.2.symm)
      (Detectors.PaddingPresentations.readsR_of_eq hrd.2 hu.2.symm) hu.2
      (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
        cellCarrierPass_pairAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw h_vv (RTX y) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂))

include h_vv lxfer in
/-- **(Section 15) on the square of the mirror probe at its total-zero lift** (the mirror statement
of `cellPDDCompareL`,
with the comparison on the conjugate total-zero pair `cellCarrierPassR_pairAgreeConj`). -/
theorem cellPDDCompareR (y : Ξ) :
    (((PLift) true).incl ▷ (X y).range) ≫
        Detectors.Alpha.powerCross (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X true ((PLift) true).n y ≫
        ((X y).range ◁ (EDagC).adjoint ((PLift) true).incl) =
      (((PLift) true).incl ▷ (X y).range) ≫
        Detectors.Alpha.powerInverse (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut) law y
          true ((PLift) true).n ≫
        ((X y).range ◁ (EDagC).adjoint ((PLift) true).incl) := by
  by_cases h0 : (LstX y) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := ExtC) (S := (ExtC).side) (side := σ) (Retr) X (URet) fix y h0)
  have rule := cellRuleR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
    y h0
  have hι : (rlc (.D true)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) (rlc (.D true)).base).hom = (hostR).k := by
    change (((hostR).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  refine (coord_isometry_of_map (Φ := ΦR)
    (rightUnitorConj_adjoint (Coord.hom_ext (M.rightPDD d).conjTranspose))
    (rightUnitorConj_idem (Coord.hom_ext (M.rightPDD d).idem))).elim fun Xo hX => hX.elim fun u hu => ?_
  have hrd := cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  exact (congrArg (fun t => (((PLift) true).incl ▷ (X y).range) ≫ t ≫
      ((X y).range ◁ (EDagC).adjoint ((PLift) true).incl))
    (Detectors.Alpha.powerCross_eq (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X true _ y rule)).trans
    ((Shc).extPadding_compare_pair (rlc) true (hacR) (hunitR) (hsdR) hι (hostR).kiso (hostR).krange (hostR).hpA (hkR)
      (hostR).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
      (Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X true y rule)
      (Detectors.Passage.inverse ((FamX).letters y (.inr (.inl true))))
      (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X true y)
      ((EActC).adjoint_mem (Detectors.Alpha.DetectorFamily.letters_actual (FamX) y (.inr (.inl true))))
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X true y rule))
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
        (side := σ) (Real) X true y rule))
      (Detectors.Alpha.inverse_rel_mul (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut) law
        y true)
      (Detectors.Alpha.inverse_rel_unit (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix (Hut)
        law y true)
      (LstX y) h0
      (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix (Hut)
        true y rule)
      (Detectors.Alpha.inverse_letters_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet)
        fix (Hut) law y (.inr (.inl true)))
      ((PLift) true).incl ((PLift) true).incl_iso u hu.1
      (Detectors.PaddingPresentations.readsL_of_eq hrd.1 hu.2.symm)
      (Detectors.PaddingPresentations.readsR_of_eq hrd.2 hu.2.symm) hu.2
      (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
        cellCarrierPassR_pairAgreeConj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw h_vv (RTX y) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂))

end Compare

/-! ### The symmetry of the crossings of the total-zero lifts -/

include h_vv lxfer in
/-- **(Section 15) for the total-zero lifts at the cell of the last pair of slots**: the crossings
of the total-zero lifts
`P_DD` of the two probes are symmetric, `c_(Y,X) c_(X,Y) = 1` (`Detectors.Alpha.liftSymm_of_powers` with the
comparisons on the squares of the two probes). -/
theorem cellPDDLiftSymm :
    Detectors.Alpha.LiftSymm (D := ExtC) (S := (ExtC).side) (side := id) (Real) (PLift) :=
  Detectors.Alpha.liftSymm_of_powers (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (PLift) (URet)
    (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (Hut)
    (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer) fun x y => by
      cases x
      · exact cellPDDCompareL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          h_vv lxfer (PLift)
          (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
          (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
            hr₀ hw h_vv lxfer) y
      · exact cellPDDCompareR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          h_vv lxfer (PLift)
          (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
          (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
            hr₀ hw h_vv lxfer) y

end SymPlGH.Evaluation.Odd.Record
