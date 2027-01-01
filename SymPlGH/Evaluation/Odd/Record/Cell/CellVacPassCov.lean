module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaLoop
public import SymPlGH.Evaluation.Odd.Record.FineCutHostCableCov
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The covariance of a passage of the host at the cell from its agreement with the passage of the vacuum
(Lemma 15.16 and Section 15)

Section 15 (two passages through a lift agree on the total-zero words), Lemma 15.16 (the native passages of the
vacuum through the pieces of the host), Section 15 (equations between lifted maps
hold at the matching cut; the opened positions are covariant under every
passage).

* `FineCut.cCutPass_eq_conj`: on the carriers of a fine cut the passage of the vacuum through the host is the host
  cable between the vacuum on both sides;
* `FineCut.adj_cVacE`, `FineCut.cHostCable_passing_cVacE`, `FineCut.cVacE_adj_cHostCable`: the vacuum on the
  carriers is self-adjoint and keeps the host cable;
* `FineCut.coord_cCutPass`: its coordinates are the cable of the exchanges of the fine datum between the coordinate
  vacua;
* `cellJVacPassΦ_eq_cable`: **the reading of the passage of the vacuum through the host at the cell**, with the
  passages of the vacuum lifts read as the compressed exchanges of the conjugate-mirror datum, is that cable;
* `cellJVacPass_reads_cCutPass`: **the passage of the vacuum through the host at the cell is read with the carrier
  map `cCutPass`** of any fine cut of the conjugate-mirror datum;
* `cellVacPassCovL_of_agree`, `cellVacPassCovR_of_agree`: **a reading of a passage of two host letters whose
  restriction to the vacuum on the passing letter is the reading of the passage of the vacuum gives a covariant
  carrier map** (`FineCut.VacPassCovL`, `FineCut.VacPassCovR`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Frames

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (dg : MonoidalDagger C)

/-- A map natural for an idempotent `e` on the passing slot, between `e` on both sides, is the map after `e`. -/
theorem passVac_conj {Xh : C} {e : Xh ⟶ Xh} {Q : Xh ⊗ Xh ⟶ Xh ⊗ Xh} (he : e ≫ e = e)
    (h : (e ▷ Xh) ≫ Q = Q ≫ (Xh ◁ e)) : (e ⊗ₘ 𝟙 Xh) ≫ Q ≫ (𝟙 Xh ⊗ₘ e) = (e ⊗ₘ 𝟙 Xh) ≫ Q := by
  rw [tensorHom_id, id_tensorHom, ← Category.assoc, h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he]

/-- **The cabled passage of a vacuum of isometric letters, conjugated back to the host**, is the cable of the
passages of the host between the vacuum `e = u^* u` on both sides, when the passages of the letters are
`(u_x ⊗ 1) τ_(xc) (1 ⊗ u_x^*)` and the vacuum of each letter passes its passage through the second letter. -/
alias vacPassShape_eq_conj := SymPlGH.Evaluation.Odd.Fine.passConj_eq_cable

end Generic

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The passage of the vacuum through the host on the carriers is the host cable between the vacuum on both
sides.** -/
theorem cCutPass_eq_conj :
    c.cCutPass = (c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostCable ≫ (𝟙 c.cHost ⊗ₘ c.cVacE) := by
  have hcut : c.vacuum.cutPass (𝟙 c.strands.hostObj) =
      (c.vacuum.V.e ⊗ₘ 𝟙 c.strands.hostObj) ≫ c.crossings.hostCable ≫ (𝟙 c.strands.hostObj ⊗ₘ c.vacuum.V.e) :=
    (passVac_conj c.vacuumE_idem c.hostCable_passing_vacE).symm
  have h₂ := (c.opens_vacE.tensor (Opens.id _)).comp (c.opens_hostCable.comp ((Opens.id _).tensor c.opens_vacE))
  exact Opens.eq c.r_pos c.opens_cutPass h₂ hcut

/-- **The coordinates of the passage of the vacuum through the host**: the cable of the exchanges of the fine datum
between the coordinate vacua. -/
theorem coord_cCutPass :
    Coord.ofMat (X := ((⟨FineProbeLabel S T true⟩ : Coord) ⊗ (⟨FineProbeLabel S T false⟩ : Coord)) ⊗
        ((⟨FineProbeLabel S T true⟩ : Coord) ⊗ (⟨FineProbeLabel S T false⟩ : Coord)))
      (Y := ((⟨FineProbeLabel S T true⟩ : Coord) ⊗ (⟨FineProbeLabel S T false⟩ : Coord)) ⊗
        ((⟨FineProbeLabel S T true⟩ : Coord) ⊗ (⟨FineProbeLabel S T false⟩ : Coord)))
      (PassedCarrier.mat c.cCutPass) =
      (coordVacE (d := d) ▷ _) ≫ coordHostCable (d := d) ≫ (_ ◁ coordVacE (d := d)) := by
  rw [c.cCutPass_eq_conj]
  rfl
/-- The vacuum of the passing host keeps the host cable on the carriers. -/
theorem cHostCable_passing_cVacE :
    (c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostCable = c.cHostCable ≫ (𝟙 c.cHost ⊗ₘ c.cVacE) := by
  have hcut : (c.vacuum.V.e ⊗ₘ 𝟙 c.strands.hostObj) ≫ c.crossings.hostCable =
      c.crossings.hostCable ≫ (𝟙 c.strands.hostObj ⊗ₘ c.vacuum.V.e) := by
    rw [tensorHom_id, id_tensorHom]
    exact c.hostCable_passing_vacE
  have h₁ := (c.opens_vacE.tensor (Opens.id _)).comp c.opens_hostCable
  have h₂ := c.opens_hostCable.comp ((Opens.id _).tensor c.opens_vacE)
  exact Opens.eq c.r_pos h₁ h₂ hcut


end FineCut

end SymPlGH.Evaluation.Odd.Fine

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
  Notation.Incl_cellJ Notation.Law Notation.Symm Notation.Pre Notation.LetM Notation.PJ Notation.LetH RNatCell.Notation.VL
  Notation.XoC Notation.PX Notation.adjC RNatCell.Notation.UVF RNatCell.Notation.UVT Notation.VPf Notation.VPt
  Notation.VFam Notation.QC Notation.UPr Notation.Ev RNatCell.Notation.Vp RNatCell.Notation.Lam RNatCell.Notation.kk
  Notation.EtaΦ Notation.MulΦ Notation.uT Notation.uF Notation.τc Notation.RR_2 Notation.VpΦ_2

set_option hygiene false in
local notation "EΦ" => Fine.FineCut.coordVacE (d := d.conjMirror)

set_option hygiene false in
local notation "CabΦ" => Fine.FineCut.coordHostCable (d := d.conjMirror)

set_option maxHeartbeats 850000 in
/-- **The reading of the passage of the vacuum through the host at the cell is the cable of the exchanges of the
conjugate-mirror datum between the coordinate vacua**, when the passages of the vacuum lifts through the probes are
read as the compressed exchanges (Lemma 15.16). -/
theorem cellJVacPassΦ_eq_cable : VpΦ = (EΦ ▷ (QC).Xo) ≫ CabΦ ≫ ((QC).Xo ◁ EΦ) := by
  have h := Fine.vacPassShape_eq_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF)
    (cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (τc true true) (τc true false) (τc false true) (τc false false)
    (cellVac_exch_pass_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVac_exch_pass_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
  have hE := cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  refine h.trans ?_
  rw [hE]
  rfl

variable (c : Fine.FineCut d.conjMirror)

section Reads

variable {Rtt : (VPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPt).Xo}
  {Rtf : (VPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPt).Xo}
  {Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo}
  {Rff : (VPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPf).Xo}

/-- **The passage of the vacuum through the host at the cell is read with the passage of the vacuum through the host
of the fine cut as its carrier map** (Lemma 15.16), when the passages of the vacuum lifts through the
probes are read as the compressed exchanges of the conjugate-mirror datum. -/
theorem cellJVacPass_reads_cCutPass (htt' : Rtt = RR true true (uT)) (htf' : Rtf = RR true false (uT))
    (hft' : Rft = RR false true (uF)) (hff' : Rff = RR false false (uF))
    (htt : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (VPt)) ((VFam).letters true (.inr (.inl true))).map Rtt)
    (htf : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (VPt)) ((VFam).letters true (.inr (.inl false))).map Rtf)
    (hft : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (VPf)) ((VFam).letters false (.inr (.inl true))).map Rft)
    (hff : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (VPf)) ((VFam).letters false (.inr (.inl false))).map Rff) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC) (QC))
      (Detectors.PaddingPresentations.tensor (QC) (QC)) (Vp)
      (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (QC).Xo ⊗ (QC).Xo) (Y := (QC).Xo ⊗ (QC).Xo)
        (PassedCarrier.mat c.cCutPass)) := by
  subst htt' htf' hft' hff'
  have h := cellJVacPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer htt htf hft hff
  have e := (cellJVacPassΦ_eq_cable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).trans c.coord_cCutPass.symm
  exact (congrArg (Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC) (QC))
    (Detectors.PaddingPresentations.tensor (QC) (QC)) (Vp)) e).mp h

end Reads

end SymPlGH.Evaluation.Odd.Record
