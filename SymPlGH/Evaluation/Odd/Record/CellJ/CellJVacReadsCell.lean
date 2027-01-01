module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacCarrier
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassJoin
public import SymPlGH.Evaluation.Odd.Fine.ExchangeVacAgreeMixed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passages of the vacuum lifts through the probes read at the cell (Section 15)

Section 15 (two eligible passages agree on every full total-zero word, here the vacuum
`P_0 D`), Section 15 (on matching corners the neutral crossing through a fine probe is the native one; for the
mixed pair use the realised passage), Lemma 15.17 (`Λ` is made of the passages of the vacuum).

* `Fine.coord_letter_cornerOne`: the reindexed reading of a passage cut on both sides by the range projection of the
  coordinate isometry of a lift is the reading of the uncut passage, compressed by the isometry;
* `cellJVacReads_of`: **the passages of the two vacuum lifts through the two probes are read as the exchanges of the
  conjugate-mirror datum, compressed by the coordinate isometries of the lifts** (`CellJVacReads`). The corner value of
  each passage is carried by the cut maps to a carrier map (`cellVacCut_readsMix_x_c`): through its own probe the cut of
  the native self-exchange (`cellVacCut_hgNat_b_b`; at the mirror strand the conjugate one, which is the self-exchange
  of the conjugate mirror), through the other probe the cut of the realised compression of the four-cycle
  (`cellVacCut_hg_false_true`, `cellVacCut_hg_true_false`), which has the cut of the host twist `τ`, resp. of
  `R_0 = τ^*`, by the vacuum (`doubleFineFourCycle_vacAgree`, `mixedReverse_vacAgree`). The letter of each lift reads
  its passage through that carrier map (`cellVacLetter_reads_true`, `cellVacLetter_reads_false`), and the cut by the
  vacuum is absorbed by the coordinate isometry of the lift, whose range projection is the vacuum projection;
* `RNatCell.cellJVacReads`: the same at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- **The cut by the vacuum is absorbed by the coordinate isometry of a lift**: for `u = U ρ` an isometry whose range
projection is `W`, the reindexed reading `(U ⊗ 1) T′ (1 ⊗ U^*)` of `T = (1 ⊗ W) E′ (W ⊗ 1)` is `(u ⊗ 1) E (1 ⊗ u^*)`
for every `E` with the same cut `(1 ⊗ W) E (W ⊗ 1)`. -/
theorem coord_letter_cornerOne {A Y Z : Coord} (U : Y ⟶ A ⊗ 𝟙_ Coord) {E' : Matrix (Z.ι × A.ι) (A.ι × Z.ι) ℂ}
    (E : Matrix (Z.ι × A.ι) (A.ι × Z.ι) ℂ) (W : Matrix A.ι A.ι ℂ) (hE : cornerOneMat E' W = cornerOneMat E W)
    (hU : (U ≫ (ρ_ A).hom) ≫ Coord.dagger.adjoint (U ≫ (ρ_ A).hom) = 𝟙 Y)
    (hW : Coord.dagger.adjoint (U ≫ (ρ_ A).hom) ≫ (U ≫ (ρ_ A).hom) = Coord.ofMat (X := A) (Y := A) W) :
    (U ▷ Z) ≫ Coord.ofMat (X := (A ⊗ 𝟙_ Coord) ⊗ Z) (Y := Z ⊗ (A ⊗ 𝟙_ Coord))
        (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Z.ι) (Equiv.prodPUnit A.ι).symm) * cornerOneMat E' W *
          Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit A.ι).symm (Equiv.refl Z.ι)).symm) ≫
        (Z ◁ Coord.dagger.adjoint U) =
      ((U ≫ (ρ_ A).hom) ▷ Z) ≫ Coord.ofMat (X := A ⊗ Z) (Y := Z ⊗ A) E ≫
        (Z ◁ Coord.dagger.adjoint (U ≫ (ρ_ A).hom)) := by
  rw [hE, coord_letter_reindex]
  have hc : Coord.ofMat (X := A ⊗ Z) (Y := Z ⊗ A) (cornerOneMat E W) =
      (Coord.ofMat (X := A) (Y := A) W ▷ Z) ≫ Coord.ofMat (X := A ⊗ Z) (Y := Z ⊗ A) E ≫
        (Z ◁ Coord.ofMat (X := A) (Y := A) W) := by
    ext1
    simp only [cornerOneMat, Coord.mat_comp, Coord.mat_ofMat, Coord.mat_whiskerRight, Coord.mat_whiskerLeft,
      Matrix.mul_assoc]
  have h1 : (U ≫ (ρ_ A).hom) ≫ Coord.ofMat (X := A) (Y := A) W = U ≫ (ρ_ A).hom := by
    rw [← hW, ← Category.assoc, hU, Category.id_comp]
  have h2 : Coord.ofMat (X := A) (Y := A) W ≫ Coord.dagger.adjoint (U ≫ (ρ_ A).hom) =
      Coord.dagger.adjoint (U ≫ (ρ_ A).hom) := by
    rw [← hW, Category.assoc, hU, Category.comp_id]
  rw [hc]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, h1, ← MonoidalCategory.whiskerLeft_comp, h2]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Corner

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

open scoped Notation.PJ RNatCell.Notation.UVF RNatCell.Notation.UVT Notation.AC Notation.IncD Notation.adjC
include hVe hpe hVz in
/-- **The passages of the vacuum lifts through the probes are read as the exchanges of the conjugate-mirror datum**,
compressed by the coordinate isometries of the lifts (Section 15): the hypothesis `CellJVacReads` of
the reading of `Λ`. -/
theorem cellJVacReads_of :
    CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer := by
  have ha := cellIncD_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
    hpe hVz
  have hab := cellIncD_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
    hpe hVz
  have iT := cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw
  have iF := cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have eT := cellVacE_coord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw
  have eF := cellVacE_coord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  -- the mirror lift through the mirror probe: the conjugate native self-exchange
  have htt := cellVacLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab true
    (cellVacCut_readsMix_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer (AC) (IncD)
      (cellVNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellVacCut_hgNat_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz))
  -- the mirror lift through the left probe: the realised reverse compression of the four-cycle
  have htf := cellVacLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab false
    (cellVacCut_readsMix_true_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer (AC) (IncD) _
      (cellVacCut_hg_true_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz))
  -- the left lift through the mirror probe: the realised compression of the four-cycle
  have hft := cellVacLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab true
    (cellVacCut_readsMix_false_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer (AC) (IncD) _
      (cellVacCut_hg_false_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz))
  -- the left lift through the left probe: the native self-exchange
  have hff := cellVacLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab false
    (cellVacCut_readsMix_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD)
      (cellVNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellVacCut_hgNat_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  -- the cuts of the realised mixed passages by the vacuum are those of `τ` and `R_0`
  have aft : cornerOneMat (cellMixMatFalse M) (d.vacuumProj false) =
      cornerOneMat (d.conjMirror.exch false true) (d.vacuumProj false) :=
    (congrArg (fun g => cornerOneMat g (d.vacuumProj false)) (cellMixMat_false_eq M)).trans
      d.doubleFineFourCycle_vacAgree
  have atf : cornerOneMat (cellMixMatTrue M) (d.vacuumProj true) =
      cornerOneMat (d.conjMirror.exch true false) (d.vacuumProj true) :=
    (congrArg (fun g => cornerOneMat g (d.vacuumProj true)) (cellMixMat_true_eq M)).trans
      d.mixedReverse_vacAgree
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ _ _ _ φ)
      (Fine.coord_letter_cornerOne (A := (PJ true).Xo) (Z := (PJ true).Xo) (UVT) (d.conjMirror.exch true true)
        (d.vacuumProj true) rfl iT eT)).mp htt
  · exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ _ _ _ φ)
      (Fine.coord_letter_cornerOne (A := (PJ true).Xo) (Z := (PJ false).Xo) (UVT) (d.conjMirror.exch true false)
        (d.vacuumProj true) atf iT eT)).mp htf
  · exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ _ _ _ φ)
      (Fine.coord_letter_cornerOne (A := (PJ false).Xo) (Z := (PJ true).Xo) (UVF) (d.conjMirror.exch false true)
        (d.vacuumProj false) aft iF eF)).mp hft
  · exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ _ _ _ φ)
      (Fine.coord_letter_cornerOne (A := (PJ false).Xo) (Z := (PJ false).Xo) (UVF) (d.conjMirror.exch false false)
        (d.vacuumProj false) rfl iF eF)).mp hff

end Corner

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The passages of the vacuum lifts through the probes of the cell are read as the compressed exchanges of the
conjugate-mirror datum** (for Lemma 15.17): the first law of the comparison code at the cell
(`JCodeLaws`). -/
theorem cellJVacReads :
    CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer :=
  cellJVacReads_of Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end RNatCell

end SymPlGH.Evaluation.Odd.Record
