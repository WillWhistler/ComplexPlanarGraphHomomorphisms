module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadFull
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule of the total-zero lifts at the cell over the whole frame bank (Section 15)

Lemma 15.16 (the projection rule of the word passages of a lift at the idempotent multiples of
actual maps; the padded densities pass on the range of the total-zero pair; for every lift `X`
and every actual `R`-bimodule projection `J` on `F_R(T)` the passage of `X` satisfies
`r_T(1_X (x) J) = (J (x) 1_X) r_T`).

Two letters pass the bent densities at the paddings of the two probes on the ranges of `P_DD` and `P̄_DD` for every map
whose padded transport is actual over the whole frame bank (`cell_pairReads`, `cell_pairReadsRConj`), so the projection
rule of the total-zero lifts holds for the supported maps over the whole bank:

* `cellExtL_pairReads_full`, `cellExtR_pairReads_full`, `cellExtL_vacuumReadsTwo_full`,
  `cellExtR_vacuumReadsTwo_full`: the readings of the bent densities of `P²` for these maps;
* `cellPDDLift_projRule_full`: **the projection rule of the word passages of the total-zero lifts of the two probes at
  the cell for the idempotent multiples of the supported maps over the whole frame bank**.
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
open SymPlGH.Evaluation.Odd.Detectors (vtens stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors (WordNatural)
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
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped RNatCell.Notation.fullc

without_info_trees
open scoped RNatCell.Notation.FullC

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

set_option maxHeartbeats 400000 in
include h_vv lxfer in
/-- **Two letters pass the bent densities at the padding of the left probe for the supported maps over the whole
bank** on the range of the total-zero pair `P_DD` of `D_L` (`cell_pairReads` at the image of `f`). -/
theorem cellExtL_pairReads_full {T T' : List Bool} (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T')
    (hf : f ∈ (FullC).actual)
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
  have hfull := RangeActual.whiskerRight (RangeActual.whiskerLeft ((rlc (.M false)).mono (Fine.pairOpenedAct_le _))
    (rangeActual_of_rangeLetterAct (extPlain_actual_le (actc) (Pre).toShores (rlc) (h₀c) (Corec) (fullc)
      (Fine.pairOpenedAct_le _) hf))) ((rlc (.Md false)).mono (Fine.pairOpenedAct_le _))
  have h := cell_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f) hfull x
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
/-- **The vacuum reads of the bent densities of `P²` at the left probe for the supported maps over the whole bank** on
the total-zero pair. -/
theorem cellExtL_vacuumReadsTwo_full :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) 2)
      (fun T => ((ExtC).side false).powerThrough ((ExtC).cablePassage ((ExtC).side false).letterPassage T) 2) (ΦL)
      (fun f => f ∈ (FullC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((ExtC).side false) (PadL)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtL_pairReads_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

set_option maxHeartbeats 400000 in
include h_vv lxfer in
/-- **Two letters pass the bent densities at the padding of the mirror probe for the supported maps over the whole
bank** on the range of the conjugate total-zero pair `P̄_DD` of `D_R` (`cell_pairReadsRConj` at the image of `f`). -/
theorem cellExtR_pairReads_full {T T' : List Bool} (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T')
    (hf : f ∈ (FullC).actual)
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
  have hfull := RangeActual.whiskerRight (RangeActual.whiskerLeft ((rlc (.M true)).mono (Fine.pairOpenedAct_le _))
    (rangeActual_of_rangeLetterAct (extPlain_actual_le (actc) (Pre).toShores (rlc) (h₀c) (Corec) (fullc)
      (Fine.pairOpenedAct_le _) hf))) ((rlc (.Md true)).mono (Fine.pairOpenedAct_le _))
  have h := cell_pairReadsRConj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer d
    (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f) hfull x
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
/-- **The vacuum reads of the bent densities of `P²` at the mirror probe for the supported maps over the whole bank**
on the conjugate total-zero pair. -/
theorem cellExtR_vacuumReadsTwo_full :
    Detectors.PaddingPresentations.VacuumReads
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) 2)
      (fun T => ((ExtC).side true).powerThrough ((ExtC).cablePassage ((ExtC).side true).letterPassage T) 2) (ΦR)
      (fun f => f ∈ (FullC).actual) :=
  Detectors.PaddingPresentations.vacuumReads_power_two_of_mulVec ((ExtC).side true) (PadR)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtR_pairReads_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

include h_vv lxfer d in
/-- **The projection rule of the word passages of the total-zero lifts of the two probes at the cell for the idempotent
multiples of the supported maps over the whole frame bank** (Section 15). -/
theorem cellPDDLift_projRule_full (b : Bool) {T : List Bool} {A : (ExtC).wordObj T ⟶ (ExtC).wordObj T}
    (hA : A ∈ (FullC).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural ((PLift) b).wordPassage (t • A) := by
  cases b
  · exact Detectors.PaddingPresentations.projRule_of_reads (s := (ExtC).side false) (PadL) ((PLift) false)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
      (cellExtL_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := ΦL) (rightUnitorConj_adjoint (Coord.hom_ext (M.leftPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.leftPDD d).idem))
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtL_vacuumReadsTwo_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer) hA t idem
  · exact Detectors.PaddingPresentations.projRule_of_reads (s := (ExtC).side true) (PadR) ((PLift) true)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
      (cellExtR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := ΦR) (rightUnitorConj_adjoint (Coord.hom_ext (M.rightPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.rightPDD d).idem))
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtR_vacuumReadsTwo_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer) hA t idem

end SymPlGH.Evaluation.Odd.Record
