module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostColumnRead
public import SymPlGH.Evaluation.Odd.Record.PadCoordUnique
public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The end cut through the passage of the vacuum is read from a fine cut at the block dimension of the cut

Lemma 15.17 (the block dimension `d_B` of the host, the controlled cup
`b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`), Lemma 15.17 (the end cuts), Section 15 (readings at the matching
cut).

* `FineCut.cEndCutPass_mul`: the carrier end cut through the passage is linear in its scale;
* `cellEndCutPass_readsAt`: **with the laws of an end cut for the end cut through the passage of a fine cut at the
  scale `k² d_B` of the cut, the end cut through the passage of the vacuum is read from it**. When the padded unit
  has a coordinate the block dimensions of the cell and of the cut agree (`cellJdB_eq`); otherwise all maps of the
  host pair are equal and the reading is rescaled.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine.FineCut

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- A scalar on a whiskered map between two maps comes out of the composite. -/
theorem smul_whiskerRight_between {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {I A H B : 𝒞} (a : H ⟶ I ⊗ H) (u : I ⟶ A) (r : A ⊗ H ⟶ B)
    (t : ℂ) : a ≫ ((t • u) ▷ H) ≫ r = t • (a ≫ (u ▷ H) ≫ r) := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **The carrier end cut through the passage is linear in its scale.** -/
theorem cEndCutPass_mul (t s : ℂ) : c.cEndCutPass (t * s) = t • c.cEndCutPass s := by
  have h : c.cCutCup (t * s) = t • c.cCutCup s := by
    unfold cCutCup
    rw [mul_smul]
  unfold cEndCutPass
  rw [h]
  exact smul_whiskerRight_between _ _ _ t

end SymPlGH.Evaluation.Odd.Fine.FineCut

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
  Notation.Incl_cellJ Notation.Law Notation.Symm Notation.Rg Notation.dBc Notation.JUnitC Notation.JMulC Notation.RawC
  Notation.DC Notation.hLr Notation.hLc Notation.PJ Notation.UF Notation.UT Notation.Φτ Notation.Φi Notation.QCn
  Notation.QC2 Notation.LamC Notation.ΦRg Notation.LPt Notation.LPf Notation.LPn Notation.ΦHM
open scoped Notation.Ev Notation.PXo Notation.UPr_2 Notation.EActC
set_option hygiene false in

set_option maxHeartbeats 1000000 in
/-- **The end cut through the passage of the vacuum is read from the end cut through the passage of a fine cut at
the scale `k² d_B` of the cut** (Lemma 15.17), given the laws of an end cut for the
latter: when the padded unit has a coordinate the block dimension of the cell is that of the cut (`cellJdB_eq`);
otherwise all maps of the host pair are equal, so the end cut is its own multiple by `d_B / dBc` and is read by the
rescaled coordinates. -/
theorem cellEndCutPass_readsAt (c : FineCut d.conjMirror)
    (hl : c.vacuum.EndCutLaws (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))))
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      (cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))
      (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) := by
  by_cases hY : Detectors.PaddingPresentations.UnitNonempty (QCn)
  · exact cellEndCutPass_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer hVe hpe hVz c hl hv
      (cellJdB_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer c
        hv.tt hv.tf hv.ft hv.ff hY)
  · obtain ⟨ΦD, hr, hc⟩ := cellEndCutPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv
    have hd : (((dBc : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (RangeCentre.dB_pos _).ne'
    have hk : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum M d.conjMirror c
    have hs : ((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ)) * (cellJk M d ^ 2 * ((dBc : ℝ) : ℂ)) =
        (c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ) := by
      rw [hk]; field_simp
    have e : cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        h_vv lxfer hVe hpe hVz = ((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ)) • cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv
          pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz :=
      Detectors.PaddingPresentations.eq_of_not_unitNonempty (QCn) hY _ _
    have hr' := Detectors.PaddingPresentations.readsL₂_smul ((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ)) hr
    have hr'' := (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) φ
      (((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ)) • ΦD)) e).mpr hr'
    refine ⟨hl, c.opens_endCutPassW _, ((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ)) • ΦD, hr'', ?_⟩
    rw [SymPlGH.Evaluation.Frames.Coord.mat_smul, hc, ← hs,
      FineCut.cEndCutPass_mul c ((c.vacuum.V.dB : ℂ) / ((dBc : ℝ) : ℂ))]
    rfl

end SymPlGH.Evaluation.Odd.Record
