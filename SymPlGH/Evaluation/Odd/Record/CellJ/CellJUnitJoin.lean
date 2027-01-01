module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJJoin
public import SymPlGH.Evaluation.Odd.Record.FineCutRange
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The unit of the comparison code at the cell joined to the fine carriers (Section 15)

Lemma 15.17 (the units of the host), Section 15, Lemma 15.17 (the unscaled unit
`ι ⊗ ι / d_B` of `J`).

* `cellHostUnit_reads`: **the unit of the host of the cell is read** as the tensor of the coordinate units of the two
  probes;
* `cellUnitPair_reads`: the pair of host units is read as the tensor of two such readings;
* `cellHostUnit_coord`, `cellUnitPair_coord`: **these readings are the coordinate images of the host unit and of the
  pair of host units of the fine carriers** at every fine cut;
* `cJRange_coord`: the reading of the range `J′` is the coordinate image of the range of the fine carriers, for a
  reading of `Λ` that is the coordinate image of the loop projection;
* `cJMulRaw_coord`: the reading of the product before scaling is the coordinate image of the product with the
  host cable compressed to the total-zero range, for a reading of the passage of `X_t ⊗ X_f` through the host whose
  compression is the compressed host cable;
* `readsL₂_eq_of_reading_eq`: two maps whose readings have equal coordinates are equal;
* `cJUnit_range_cell`: **the unit of the comparison code at the cell lies in the range `J′`**, from the law on the
  carriers of any fine cut of the conjugate-mirror datum.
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

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.PJ Notation.etaC

/-- **The unit of the host of the cell is read as the tensor of the coordinate units of the two probes.** -/
theorem cellHostUnit_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.unit (PJ true).left_cancel (PJ
        true).right_cancel) (Detectors.PaddingPresentations.tensor (PJ true) (PJ false)) (etaC)
      ((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))) :=
  readsL₂_twistedUnit _ _ (cellPadJ_unit_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw) (cellPadJ_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw)

/-- The unit of the probe `true` read through its coordinates at the matching cut is the coordinate unit. -/
theorem cellPadUnit_true :
    (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) =
      (SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer O
          hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) : 𝟙_
          SymPlGH.Evaluation.Frames.Coord ⟶ (PJ true).Xo) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true).ι ℂ))ᴴ * onesCol (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw true).ι *
      (1 : Matrix (𝟙_ SymPlGH.Evaluation.Frames.Coord).ι (𝟙_ SymPlGH.Evaluation.Frames.Coord).ι ℂ) = onesCol (cellPadXo
          M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The unit of the probe `false` read through its coordinates at the matching cut is the coordinate unit. -/
theorem cellPadUnit_false :
    (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)) =
      (SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer O
          hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) : 𝟙_
          SymPlGH.Evaluation.Frames.Coord ⟶ (PJ false).Xo) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false).ι ℂ))ᴴ * onesCol (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw false).ι *
      (1 : Matrix (𝟙_ SymPlGH.Evaluation.Frames.Coord).ι (𝟙_ SymPlGH.Evaluation.Frames.Coord).ι ℂ) = onesCol (cellPadXo
          M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The pair of host units of the cell is read** as the tensor of two readings of the host unit. -/
theorem cellUnitPair_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.unit (PJ true).left_cancel (PJ
        true).right_cancel)
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ false))
        (Detectors.PaddingPresentations.tensor (PJ true) (PJ false))) ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))
      ((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ (((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙 (𝟙_
          SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))) ⊗ₘ ((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙
            (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))))) :=
  readsL₂_twistedUnit _ _ (cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw) (cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw)

/-- **The reading of the host unit is the coordinate image of the host unit of the fine carriers** at every fine cut.
-/
theorem cellHostUnit_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d₀) :
    SymPlGH.Evaluation.Frames.Coord.mat (((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙 (𝟙_
        SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))) : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (PJ true).Xo ⊗
            (PJ false).Xo) = PassedCarrier.mat c.cHostUnit := by
  simp only [cellPadUnit_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw,
      cellPadUnit_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  rfl

/-- **The reading of the pair of host units is the coordinate image of the pair of host units of the fine carriers**
at every fine cut. -/
theorem cellUnitPair_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d₀) :
    SymPlGH.Evaluation.Frames.Coord.mat ((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ (((λ_ (𝟙_
        SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)))) ⊗ₘ ((λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫ ((𝟙
            (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ (𝟙 (𝟙_ SymPlGH.Evaluation.Frames.Coord) ≫
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := cellPadXo M xfer O hV hp
            pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (onesCol (cellPadXo M xfer
            O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false))))) :
      𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo)) =
      PassedCarrier.mat c.cUnitPair := by
  simp only [cellPadUnit_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw,
      cellPadUnit_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  rfl

open scoped Notation.EDagC Notation.Co Notation.Incl_cellJ Notation.UF Notation.UT Notation.Φτ Notation.Φi Notation.QCn
  Notation.QC2 Notation.LamC Notation.ΦRg

/-- **The reading of the range `J′` is the coordinate image of the range of the fine carriers**, for a reading of `Λ`
that is the coordinate image of the loop projection. -/
theorem cJRange_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left}
    (hx : d₀.exch false true = d.exch false true) (ht : d₀.totalZeroPair true = d.totalZeroPair true)
    (hf : d₀.totalZeroPair false = d.totalZeroPair false) (c : FineCut d₀) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ
        true).Xo ⊗ (PJ false).Xo)}
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop) :
    SymPlGH.Evaluation.Frames.Coord.mat (X := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (Y :=
        (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (ΦRg ΦΛ) = PassedCarrier.mat c.cJRange := by
  have h0 := cellT0_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hx
      ht hf c
  have hL : SymPlGH.Evaluation.Frames.Coord.mat (X := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ
      false).Xo))) (Y := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (ΦRg ΦΛ) =
      SymPlGH.Evaluation.Frames.Coord.mat (X := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (Y
          := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo)))
          (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ≫ (Φi)) * (SymPlGH.Evaluation.Frames.Coord.mat (X :=
          (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (Y := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗
          ((PJ true).Xo ⊗ (PJ false).Xo))) (ΦΛ ⊗ₘ ΦΛ) * SymPlGH.Evaluation.Frames.Coord.mat (X := (((PJ true).Xo ⊗ (PJ
          false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) (Y := (((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ
          false).Xo))) (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ≫ (Φi))) := by
    simp only [SymPlGH.Evaluation.Frames.Coord.mat_comp, Matrix.mul_assoc]
  rw [hL]
  simp only [h0, SymPlGH.Evaluation.Frames.Coord.mat_tensorHom, hΛ, c.cJRange_eq_conj, PassedCarrier.mat_comp,
      PassedCarrier.mat_tensorHom,
    Matrix.mul_assoc]
  rfl

/-- Two maps whose readings are equal are equal. -/
theorem readsL₂_eq_of_reading_eq {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
    {κ : Detectors.PadCoordReading d'} {Mp Hp X Y : C'}
    {Pr : Detectors.PaddingPresentations κ Mp Hp X} {Pr' : Detectors.PaddingPresentations κ Mp Hp Y}
    {φ ψ : X ⟶ Y} {Φ Ψ : Pr.Xo ⟶ Pr'.Xo} (h : Detectors.PaddingPresentations.ReadsL₂ Pr Pr' φ Φ)
    (h' : Detectors.PaddingPresentations.ReadsL₂ Pr Pr' ψ Ψ) (e : SymPlGH.Evaluation.Frames.Coord.mat Φ =
        SymPlGH.Evaluation.Frames.Coord.mat Ψ) : φ = ψ :=
  Detectors.PaddingPresentations.readsL₂_unique h (SymPlGH.Evaluation.Frames.Coord.hom_ext e ▸ h')

set_option maxHeartbeats 750000 in
/-- **The unit of the comparison code at the cell lies in the range `J′`** (Lemma 15.17), from the law on the carriers
of any fine cut of the conjugate-mirror datum, for a reading `ΦΛ` of `Λ` that is the coordinate image of the loop
projection. -/
theorem cJUnit_range_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop) :
    cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer ≫
        cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz = cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        h_vv lxfer := by
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hcomp := Detectors.PaddingPresentations.readsL₂_comp hU (cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz hΛr)
  have hraw := readsL₂_eq_of_reading_eq hcomp hU (by
    have hj := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
      (d.conjMirror_totalZeroPair false) c hΛ
    have hu := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw c
    have hc := congrArg PassedCarrier.mat c.cUnitPair_range
    exact ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hj hu)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans hc).trans hu.symm))
  delta cJUnit
  rw [Linear.smul_comp]
  exact congrArg (fun f => _ • f) hraw

open scoped Notation.LPt Notation.LPf Notation.LPn Notation.ΦHM Notation.ΦMR

/-- **The reading of the product before scaling is the coordinate image of the compressed product of the fine
carriers**, for a reading `T` of the passage of `X_t ⊗ X_f` through the host whose compression is the compressed host
cable on the carriers. -/
theorem cJMulRaw_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left}
    (hx : d₀.exch false true = d.exch false true) (c : FineCut d₀)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    SymPlGH.Evaluation.Frames.Coord.mat (ΦMR T) = PassedCarrier.mat c.cPairMulRawT := by
  have hm : SymPlGH.Evaluation.Frames.Coord.mat (X := (QCn).Xo ⊗ (QCn).Xo) (Y := (QCn).Xo) (ΦHM) = PassedCarrier.mat
      c.cHostMul :=
    cellHostMul_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hx c
  exact ((Fine.mat_coordMulRaw _ _ _).trans (congrArg₂ Fine.mulRawShape hTc hm)).trans c.mat_cPairMulRawT.symm

end SymPlGH.Evaluation.Odd.Record
