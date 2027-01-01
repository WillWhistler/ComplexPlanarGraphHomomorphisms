module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadJReads
public import SymPlGH.Evaluation.Odd.Fine.PresentedTwist
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The product of the host of the cell read at the matching cut (Lemmas 15.17 and 15.16, the padding)

Lemma 15.17 (the host `C = P_t ⊗_τ P_f`), Section 15 (an equation between such lifted maps holds
when it holds at the matching cut), Lemma 15.16, the padding.

* `cellHostMul_reads`: **the product of the host `C = Q ⊗_τ P` of the cell is read** by the padded presentations of
  the two probes at the matching cut as the twisted product of the coordinates: the twist through the mixed exchange of
  the fine family, then the coordinate COPY products of the two probes.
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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.UReal_cellJ Notation.Real_cellJ Notation.Retr
  Notation.URet Notation.Hut_cellJ Notation.PLift Notation.PFam Notation.Co Notation.CrossE Notation.muC Notation.etaC
  Notation.Incl_cellJ Notation.Law Notation.Symm Notation.Pre Notation.LetM Notation.PJ Notation.LetH


/-- **The product of the host of the cell is read as the twisted COPY product of the coordinates** (Lemma 15.17). -/
theorem cellHostMul_reads :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ false))
        (Detectors.PaddingPresentations.tensor (PJ true) (PJ false)))
      (Detectors.PaddingPresentations.tensor (PJ true) (PJ false)) (muC)
      (twist (PJ true).Xo (PJ false).Xo
          (SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) (d.F.exchange false true).exchange) ≫
        ((((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) ⊗ₘ
          (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw true ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw true)
            (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              true) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ ≫
          SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ
        (((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) ⊗ₘ
          (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw false ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw false)
            (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              false) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ ≫
          SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))) :=
  readsL₂_twistedMul (cellCross_readsPair_fine M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    (cellPadJ_mul_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (cellPadJ_mul_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw)

open scoped Notation.LPt Notation.LPf Notation.UF Notation.UT Notation.Mid
/-- The coordinates of the mixed exchange of the fine family at the matching cut. -/
def cellΦτ : (PJ false).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (PJ false).Xo :=
  SymPlGH.Evaluation.Frames.Coord.ofMat (d.F.exchange false true).exchange

/-- The matrix of the twisted map `Φτ` of the cell. -/
theorem cellΦτ_mat :
    SymPlGH.Evaluation.Frames.Coord.mat (cellΦτ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        d l₀ hl₀ r₀ hr₀ hw) =
      (d.F.exchange false true).exchange := rfl

open scoped Notation.Φτ

/-- **The middle crossing of two host letters is read as the twist of the coordinates through the mixed exchange.** -/
theorem cellJMid_reads :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ false))
        (Detectors.PaddingPresentations.tensor (PJ true) (PJ false)))
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ true))
        (Detectors.PaddingPresentations.tensor (PJ false) (PJ false)))
      (Mid) (twist (PJ true).Xo (PJ false).Xo (Φτ)) :=
  readsL₂_twist (PJ true) (PJ false) (cellCross_readsPair_fine M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)

/-- **The total-zero lift of the mirror probe on the square of the probe is read as the coordinate isometry of the
lift**, through the right unitor. -/
theorem cellJSq_reads_true :
    Detectors.PaddingPresentations.ReadsL₂ (LPt) (Detectors.PaddingPresentations.tensor (PJ true) (PJ true))
      (cellJSq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true) ((UT) ≫
        ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom)) :=
  readsL₂_comp_rightUnitor (PJ true) (Fine.readsL₂_restrict_incl _ ((PLift) true).incl ((PLift) true).incl_iso (UT)
    (cellLiftU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The total-zero lift of the left probe on the square of the probe is read as the coordinate isometry of the
lift**, through the right unitor. -/
theorem cellJSq_reads_false :
    Detectors.PaddingPresentations.ReadsL₂ (LPf) (Detectors.PaddingPresentations.tensor (PJ false) (PJ false))
      (cellJSq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false) ((UF)
        ≫ ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom)) :=
  readsL₂_comp_rightUnitor (PJ false) (Fine.readsL₂_restrict_incl _ ((PLift) false).incl ((PLift) false).incl_iso (UF)
    (cellLiftU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The inclusion of `X_t ⊗ X_f` into the pair of host letters is read** as the tensor of the readings of the two
lifts followed by the adjoint of the twist through the mixed exchange. -/
theorem cellJIncl_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPt) (LPf))
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ false))
        (Detectors.PaddingPresentations.tensor (PJ true) (PJ false)))
      (cellJIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
      ((((UT) ≫ ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom)) ⊗ₘ ((UF) ≫ ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom))) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (twist (PJ true).Xo (PJ false).Xo (Φτ))) :=
  readsL₂_pairIncl (cellJSq_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw) (cellJSq_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw)
    (cellJMid_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

open scoped Notation.QCn Notation.LPn Notation.Φi

/-- **`r_(J,C)` on the pair of host letters is read** as the reading of the passage of `X_t ⊗ X_f` through the host,
conjugated by the reading of the inclusion of `X_t ⊗ X_f` (Lemma 15.17). -/
theorem cellJPair3_reads {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (QCn) (QCn)) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (Detectors.PaddingPresentations.tensor (QCn) (QCn)))
      (cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
          hVe hpe hVz)
      ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫ ((QCn).Xo ◁ (Φi))) :=
  readsL₂_conj_pass (Pr := Detectors.PaddingPresentations.tensor (QCn) (QCn)) (P' := LPn) (QCn)
    (ι := (EDagC).adjoint (Incl)) (ι' := Incl) (u := SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi)) (u' := Φi)
    (Detectors.PaddingPresentations.readsL₂_adjoint (cellJIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz))
    (cellJIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz) hT

open scoped Notation.ΦHM

/-- **The product before scaling on two pairs of host letters is read** (Lemma 15.17). -/
theorem cJMulRaw_reads {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (QCn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (QCn)))
      (Detectors.PaddingPresentations.tensor (QCn) (QCn))
      (cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
          hVe hpe hVz)
      ((α_ ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo (QCn).Xo).inv ≫
        (((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫ ((QCn).Xo ◁ (Φi))) ▷ (QCn).Xo) ≫
        (α_ (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo).hom ≫ ((QCn).Xo ◁ (α_ (QCn).Xo (QCn).Xo (QCn).Xo).hom) ≫
        (α_ (QCn).Xo (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo)).inv ≫ ((ΦHM) ⊗ₘ (ΦHM))) :=
  readsL₂_pairMulRaw (PC := QCn) (pair3 := cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) (mu := muC)
    (Ψ := (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫ ((QCn).Xo ◁ (Φi))) (Φμ := ΦHM)
    (cellJPair3_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz hT)
    (cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

open scoped Notation.QC2 Notation.LamC Notation.ΦRg Notation.ΦMR

/-- **The range of the comparison code before the end cuts is read** from a reading `ΦΛ` of the projection `Λ` onto the
crossed commutant: `Λ ⊗ Λ` conjugated into the range of the inclusion of `X_t ⊗ X_f` and back (Lemma 15.17). -/
theorem cJRange_reads {ΦΛ : (QCn).Xo ⟶ (QCn).Xo}
    (hΛ : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) :
    Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) (ΦRg ΦΛ) :=
  readsL₂_rangeConj (PR := LPn) (P := QC2) (i := Incl) (u := Φi) (cellJIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    (L := (LamC) ⊗ₘ (LamC)) (ΦL := ΦΛ ⊗ₘ ΦΛ) (Detectors.PaddingPresentations.readsL₂_tensor hΛ hΛ)

end SymPlGH.Evaluation.Odd.Record
