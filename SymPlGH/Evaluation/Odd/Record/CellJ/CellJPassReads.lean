module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftReads
public import SymPlGH.Evaluation.Odd.Fine.PresentedPassages
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the pair of total-zero lifts through the host, read at the matching cut (Lemmas 15.16 and 15.17)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection that `P_B`
induces on the corresponding word in `P`; the padding), Section 15, Lemma 15.17 (only the passage
of a pair through the third letter is used).

At the cell of the last pair of slots:

* `cellLiftΦ_false`, `cellLiftΦ_true` (with `_adjoint`, `_idem`): `P_DD` of each probe in the padded coordinates of
  the square of the probe at the matching cut; `cellLiftUFalse`, `cellLiftUTrue` (with `_iso`, `_proj`): a
  coordinate isometry onto its range;
* `cellLiftPres_false`, `cellLiftPres_true`: **the padded presentations of the total-zero lifts at the matching cut**,
  the restrictions of those of the squares of the probes (`PaddingPresentations.lift`);
* `cellJPass_reads`: **the passage of `X_t ⊗ X_f` through the host `C = P_t ⊗ P_f` is read** by the presentations of
  the two lifts and of the two probes, as the composite of the readings of the four passages of a lift through a
  probe (`cellLiftLetter_reads`), each given by a reading of its corner value.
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

/-- **`P_DD` of the left probe in the padded coordinates of its square at the matching cut.** -/
abbrev cellLiftΦ_false :
    (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).Xo ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).Xo :=
  cellPDDXL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- **`P_DD` of the mirror probe in the padded coordinates of its square at the matching cut.** -/
abbrev cellLiftΦ_true :
    (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).Xo ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).Xo :=
  cellPDDXR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The map `Φ` of the left lift is the range projection `v vᴴ` of an isometry `v`. -/
theorem cellLiftΦ_false_range :
    ∃ (r : ℕ) (v : Matrix (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).Xo.ι (Fin r) ℂ),
      vᴴ * v = 1 ∧ v * vᴴ = SymPlGH.Evaluation.Frames.Coord.mat
        (cellLiftΦ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (rightUnitorConj_adjoint (SymPlGH.Evaluation.Frames.Coord.hom_ext (M.leftPDD d).conjTranspose)))
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (rightUnitorConj_idem (SymPlGH.Evaluation.Frames.Coord.hom_ext (M.leftPDD d).idem)))

/-- The map `Φ` of the right lift is the range projection `v vᴴ` of an isometry `v`. -/
theorem cellLiftΦ_true_range :
    ∃ (r : ℕ) (v : Matrix (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).Xo.ι (Fin r) ℂ),
      vᴴ * v = 1 ∧ v * vᴴ = SymPlGH.Evaluation.Frames.Coord.mat
        (cellLiftΦ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (rightUnitorConj_adjoint (SymPlGH.Evaluation.Frames.Coord.hom_ext (M.rightPDD d).conjTranspose)))
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (rightUnitorConj_idem (SymPlGH.Evaluation.Frames.Coord.hom_ext (M.rightPDD d).idem)))

/-- **The coordinate isometry onto the range of `P_DD` of the left probe** at the matching cut. -/
def cellLiftUFalse :
    (⟨Fin (cellLiftΦ_false_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw).choose⟩ : SymPlGH.Evaluation.Frames.Coord) ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).Xo :=
  SymPlGH.Evaluation.Frames.Coord.ofMat (cellLiftΦ_false_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose

/-- **The coordinate isometry onto the range of `P_DD` of the mirror probe** at the matching cut. -/
def cellLiftUTrue :
    (⟨Fin (cellLiftΦ_true_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw).choose⟩ : SymPlGH.Evaluation.Frames.Coord) ⟶
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).Xo :=
  SymPlGH.Evaluation.Frames.Coord.ofMat (cellLiftΦ_true_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose

/-- The isometry of the left lift is an isometry. -/
theorem cellLiftU_false_iso :
    cellLiftUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (cellLiftUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) =
      𝟙 _ :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (cellLiftΦ_false_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose_spec.1

/-- The isometry of the right lift is an isometry. -/
theorem cellLiftU_true_iso :
    cellLiftUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (cellLiftUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) =
      𝟙 _ :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (cellLiftΦ_true_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose_spec.1

/-- The range of the isometry of the left lift. -/
theorem cellLiftU_false_proj :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (cellLiftUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ≫
      cellLiftUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw =
      cellLiftΦ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (cellLiftΦ_false_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose_spec.2

/-- The range of the isometry of the right lift. -/
theorem cellLiftU_true_proj :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (cellLiftUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ≫
      cellLiftUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw =
      cellLiftΦ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (cellLiftΦ_true_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).choose_spec.choose_spec.2

open scoped Notation.UF Notation.UT

set_option maxHeartbeats 1100000 in
/-- The left half of the passage of the left lift, read at the matching cut. -/
theorem cellLiftHL_false : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Shc).read)).map
    ((.letter (Sum.inr (LetM)) ◁ (((PLift) false).proj ▷ A)) ▷ .letter (Sum.inr (LetH))) =
    ((Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).presL A).hom ≫
      ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
          (UF) ≫
        (UF)) ▷ _) ≫
      ((Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).presL A).inv := by
  intro A
  rw [cellLiftU_false_proj]
  exact (cellPDD_joint_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw).1 A

set_option maxHeartbeats 1100000 in
/-- The right half of the passage of the left lift, read at the matching cut. -/
theorem cellLiftHR_false : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Shc).read)).map
    ((.letter (Sum.inr (LetM)) ◁ (A ◁ ((PLift) false).proj)) ▷ .letter (Sum.inr (LetH))) =
    ((Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).presR A).hom ≫
      (_ ◁ (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
          (UF) ≫
        (UF))) ≫
      ((Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2).presR A).inv := by
  intro A
  rw [cellLiftU_false_proj]
  exact (cellPDD_joint_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw).2 A

/-- **The padded presentations of the total-zero lift of the left probe at the matching cut**: the restrictions
of those of the square of the probe along the coordinate isometry onto `P_DD` (Lemma 15.16). -/
abbrev cellLiftPres_false :=
  Detectors.PaddingPresentations.lift (PJ false) ((PLift) false)
    (UF)
    (cellLiftU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)
    (cellLiftHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)
    (cellLiftHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)

set_option maxHeartbeats 1100000 in
/-- The left half of the passage of the right lift, read at the matching cut. -/
theorem cellLiftHL_true : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Shc).read)).map
    ((.letter (Sum.inr (LetM)) ◁ (((PLift) true).proj ▷ A)) ▷ .letter (Sum.inr (LetH))) =
    ((Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).presL A).hom ≫
      ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
          (UT) ≫
        (UT)) ▷ _) ≫
      ((Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).presL A).inv := by
  intro A
  rw [cellLiftU_true_proj]
  exact (cellPDD_joint_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw).1 A

set_option maxHeartbeats 1100000 in
/-- The right half of the passage of the right lift, read at the matching cut. -/
theorem cellLiftHR_true : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Shc).read)).map
    ((.letter (Sum.inr (LetM)) ◁ (A ◁ ((PLift) true).proj)) ▷ .letter (Sum.inr (LetH))) =
    ((Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).presR A).hom ≫
      (_ ◁ (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
          (UT) ≫
        (UT))) ≫
      ((Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2).presR A).inv := by
  intro A
  rw [cellLiftU_true_proj]
  exact (cellPDD_joint_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw).2 A

/-- **The padded presentations of the total-zero lift of the mirror probe at the matching cut**: the restrictions
of those of the square of the probe along the coordinate isometry onto `P_DD` (Lemma 15.16). -/
abbrev cellLiftPres_true :=
  Detectors.PaddingPresentations.lift (PJ true) ((PLift) true)
    (UT)
    (cellLiftU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)
    (cellLiftHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)
    (cellLiftHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)

open scoped Notation.LPt Notation.LPf Notation.QC

/-- **The passage of `X_t ⊗ X_f` through the host is read** by the presentations of the two lifts and of the two
probes (Section 15): from readings of the four passages of a lift through a probe, cabled over the two
probes and composed over the two lifts. -/
theorem cellJPass_reads
    {Rtt : (LPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (LPt).Xo}
    (htt : Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPt) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (LPt)) ((PFam).letters true (.inr (.inl true))).map Rtt)
    {Rtf : (LPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (LPt).Xo}
    (htf : Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPt) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (LPt)) ((PFam).letters true (.inr (.inl false))).map Rtf)
    {Rft : (LPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (LPf).Xo}
    (hft : Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPf) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (LPf)) ((PFam).letters false (.inr (.inl true))).map Rft)
    {Rff : (LPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (LPf).Xo}
    (hff : Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPf) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (LPf)) ((PFam).letters false (.inr (.inl false))).map Rff) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor
        (Detectors.PaddingPresentations.tensor (LPt) (LPf)) (QC))
      (Detectors.PaddingPresentations.tensor (QC) (Detectors.PaddingPresentations.tensor (LPt) (LPf)))
      (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer).map
      ((α_ (LPt).Xo (LPf).Xo (QC).Xo).hom ≫
        ((LPt).Xo ◁ ((α_ (LPf).Xo (PJ true).Xo (PJ false).Xo).inv ≫ (Rft ▷ (PJ false).Xo) ≫
          (α_ (PJ true).Xo (LPf).Xo (PJ false).Xo).hom ≫ ((PJ true).Xo ◁ Rff) ≫
          (α_ (PJ true).Xo (PJ false).Xo (LPf).Xo).inv)) ≫
        (α_ (LPt).Xo (QC).Xo (LPf).Xo).inv ≫
        (((α_ (LPt).Xo (PJ true).Xo (PJ false).Xo).inv ≫ (Rtt ▷ (PJ false).Xo) ≫
          (α_ (PJ true).Xo (LPt).Xo (PJ false).Xo).hom ≫ ((PJ true).Xo ◁ Rtf) ≫
          (α_ (PJ true).Xo (PJ false).Xo (LPt).Xo).inv) ▷ (LPf).Xo) ≫
        (α_ (QC).Xo (LPt).Xo (LPf).Xo).hom) :=
  readsL₂_tensorLeft _ _ (readsL₂_cable _ _ htt htf) (readsL₂_cable _ _ hft hff)

open scoped Notation.UFixA RNatCell.Notation.ULawA RNatCell.Notation.DW

variable (A : Bool → BimCat (cornerRefFrobenius hV))
  (a : ∀ b, A b ⟶ SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) ((DW) b))
  (ha : ∀ b, a b ≫ BimCat.bimMonoidalDagger.adjoint (a b) = 𝟙 (A b))
  (habs : ∀ b, (BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Shc).read (Sum.inr (LetM)) =
    𝟙 _)

include ha habs in
/-- **The passage of the total-zero lift of the mirror probe through a probe is read** by the
presentations of the lift and of the probe as `(u ⊗ 1) T (1 ⊗ u^*)`, for any reading `T` of its corner value by the
presentations of the matching corners of the cuts (`cellLiftLetter_reads`). -/
theorem cellJLetter_reads_true (c : Bool)
    {T : Matrix ((PJ c).Xo.ι × (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true)
        ((PLift) true).n).Xo.ι)
      ((Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) ((PLift) true).n).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side true) (PJ true) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true) ((PLift) true).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a c)
      (cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side :=
        id) (PLift) (UFixA) (ULawA) A a true c) T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPt) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c) (LPt))
      ((PFam).letters true (.inr (.inl c))).map
      ((UT ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T ≫
        ((PJ c).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UT)) :=
  cellLiftLetter_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (side := id) (PLift) (UFixA) (ULawA) A a ha habs true c (UT)
    (cellLiftU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw)
    (cellLiftHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw)
    (cellLiftHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw) hT

include ha habs in
/-- **The passage of the total-zero lift of the left probe through a probe is read** by the
presentations of the lift and of the probe as `(u ⊗ 1) T (1 ⊗ u^*)`, for any reading `T` of its corner value by the
presentations of the matching corners of the cuts (`cellLiftLetter_reads`). -/
theorem cellJLetter_reads_false (c : Bool)
    {T : Matrix ((PJ c).Xo.ι × (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false)
        ((PLift) false).n).Xo.ι)
      ((Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) ((PLift) false).n).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side false) (PJ false) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false) ((PLift) false).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a c)
      (cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side :=
        id) (PLift) (UFixA) (ULawA) A a false c) T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPf) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c) (LPf))
      ((PFam).letters false (.inr (.inl c))).map
      ((UF ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T ≫
        ((PJ c).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UF)) :=
  cellLiftLetter_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (side := id) (PLift) (UFixA) (ULawA) A a ha habs false c (UF)
    (cellLiftU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw)
    (cellLiftHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw)
    (cellLiftHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw) hT

end SymPlGH.Evaluation.Odd.Record
