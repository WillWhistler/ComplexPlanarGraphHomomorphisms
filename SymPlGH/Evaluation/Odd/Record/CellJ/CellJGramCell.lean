module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramFine
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostColumnRead
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Gram of the product at the cell is a natural number (Lemma 15.17)

Lemma 15.17 (v v^* on J_(ij) is the number of ways of writing a grade of H_i cap H_j as a
sum of two, that is |H_i cap H_j| times I; by the powers rule it has one positive eigenvalue n).

* `cJGram_carrier_cell`: the Gram identity of the product at the cell is read as the Gram identity on the
  carriers of a fine cut;
* `cJGram_count_cell`: **the Gram of the scaled product at the cell is `n J′` for a natural number
  `0 < n ≤ q²`** (the powers rule at the cell, `cJGram_cell`, and the count at the fine cut, `jGram_count_carrier`,
  the block dimensions of the cell and of the cut being equal, `cellJdB_eq`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory

/-- The Gram of a multiple of a map is the multiple of its Gram by the squared modulus. -/
theorem gram_smul {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (dg : MonoidalDagger C) {X Y : C} (s ρ : ℂ) (v : X ⟶ Y)
    (P : Y ⟶ Y) (h : dg.adjoint v ≫ v = ρ • P) :
    dg.adjoint (s • v) ≫ (s • v) = ((starRingEnd ℂ) s * s * ρ) • P := by
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, h, smul_smul, smul_smul]

/-- The scalar of the Gram of a product scaled by `x k²`, for `k²` the square of a real number. -/
theorem scaled_gram_scalar {x y kv ρ : ℝ} {kk : ℂ} (hx : x = y) (hk : kk ^ 2 = (kv : ℂ) ^ 2) :
    (starRingEnd ℂ) ((x : ℂ) * kk ^ 2) * ((x : ℂ) * kk ^ 2) * (ρ : ℂ) = (((y : ℂ) * (kv : ℂ) ^ 2) ^ 2) * (ρ : ℂ) := by
  subst hx
  rw [hk, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Corner


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.JUnit

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.EActC

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.RawCut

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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

set_option maxHeartbeats 330000 in
/-- **The Gram identity of the product at the cell is read as the Gram identity on the carriers** of a fine cut of
the conjugate-mirror datum, unless the padded unit of the reading has no coordinate, when all maps of the host pair
are equal. -/
theorem cJGram_carrier_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)))
    {ρ : ℂ} (hG : (EDagC).adjoint (RawCut) ≫ (RawCut) = ρ • (Rg)) :
    PassedCarrier.adj ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange) ≫
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange = ρ • c.cJRange ∨
    ∀ f g : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co), f = g := by
  by_cases hY : Detectors.PaddingPresentations.UnitNonempty (QC2)
  swap
  · exact Or.inr (Detectors.PaddingPresentations.eq_of_not_unitNonempty (QC2) hY)
  refine Or.inl ?_
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hW' := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
    (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hGr := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_adjoint hW') hW'
  have eΦ := Detectors.PaddingPresentations.readsL₂_coord_eq_of_eq hGr
    (Detectors.PaddingPresentations.readsL₂_smul ρ hR) hG hY
  have hX := cJPairMul_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c hΛ hTc
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hlaw : ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT) ≫ c.cJRange =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange := by
    rw [c.cJRange_pairMulRawT, Category.assoc]
  have hmv := ((Matrix.mul_assoc _ _ _).trans (congrArg₂ HMul.hMul hjW hX)).trans
      ((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hlaw))
  refine PassedCarrier.hom_ext ?_
  exact ((congrArg₂ HMul.hMul hmv (congrArg Matrix.conjTranspose hmv)).symm.trans
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat eΦ)).trans
    ((SymPlGH.Evaluation.Frames.Coord.mat_smul _ _).trans (congrArg (ρ • ·) hjW))

set_option maxRecDepth 8000 in
/-- The Gram of the scaled product at the cell from the Gram of the product before scaling, when the block dimension
of the cell is that of a fine cut. -/
theorem cJMul_gram_scaled (c : FineCut d.conjMirror) {ρ : ℝ}
    (hG : (EDagC).adjoint (RawCut) ≫ (RawCut) = (ρ : ℂ) • (Rg)) (hdB : (dBc : ℝ) = c.vacuum.V.dB) :
    (EDagC).adjoint (JMul) ≫ (JMul) = ((((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2) * (ρ : ℂ)) • (Rg) := by
  have hk : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum M d.conjMirror c
  have hJ : (JMul) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (RawCut) := rfl
  exact ((congrArg (fun v => (EDagC).adjoint v ≫ v) hJ).trans
    (gram_smul (EDagC) (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) (ρ : ℂ) (RawCut) (Rg) hG)).trans
    (congrArg (· • (Rg)) (scaled_gram_scalar hdB hk))

/-- The scale `d_B k²` of the vacuum of a fine cut is nonzero. -/
theorem FineCut.vacuum_scale_ne {d' : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d') :
    ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ≠ 0 := by
  have hk0 : (c.vacuum.k : ℂ) ≠ 0 := fun h1 => by
    have h2 := c.vacuum.k_mul
    rw [h1, zero_mul] at h2
    exact zero_ne_one h2
  exact mul_ne_zero (RangeCentre.dB_ne_zero (B := c.vacuum.V)) (pow_ne_zero 2 hk0)

set_option maxRecDepth 8000 in
/-- **The Gram of the product at the cell is a natural multiple of the range** (Lemma 15.17: v v^* on J_(ij) is
|H_i cap H_j| times I; it has one positive eigenvalue n): for a fine cut of the conjugate-mirror datum
(whose block dimension is that of the cell, `cellJdB_eq`), the Gram of the product at the cell is
`n J′` for a natural number `0 < n ≤ q²`. The powers rule at the cell gives `r J′` with `r > 0` (`cJGram_cell`); its
reading is the Gram identity on the carriers (`cJGram_carrier_cell`), so at the fine cut (`jGram_count_carrier`)
`(d_B k²)² r` is a natural number at most `q²`; when the padded unit has no coordinate all maps of the host pair are
equal and `n = 1`. -/
theorem cJGram_count_cell (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hc : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ∃ n : ℕ, 0 < n ∧ n ≤ q ^ 2 ∧ (EDagC).adjoint (JMul) ≫ (JMul) = (n : ℂ) • (Rg) := by
  by_cases hY : Detectors.PaddingPresentations.UnitNonempty (QC2)
  swap
  · exact ⟨1, one_pos, Nat.one_le_pow _ _ positive,
      Detectors.PaddingPresentations.eq_of_not_unitNonempty (QC2) hY _ _⟩
  have hdB : (dBc : ℝ) = c.vacuum.V.dB :=
    cellJdB_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer c
      hv.tt hv.tf hv.ft hv.ff hY
  have hGc := cJGram_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hv hc
  refine hGc.elim fun ρ hrG => ?_
  have hr := hrG.1
  have hG := hrG.2
  have hs := cJMul_gram_scaled M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz c hG hdB
  have hq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ positive
  refine hc.elim fun T hTT => ?_
  have h1 := hTT.1
  have h2 := hTT.2
  have hL1 := hLr hv
  have hL2 := hLc c
  refine (cJGram_carrier_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hL1 hL2 h1 h2 hG).elim (fun hcar => ?_) (fun hall => ?_)
  · refine (c.jGram_count_carrier hcar).elim fun n hnE => ?_
    have hn := hnE.1
    have e := hnE.2
    refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, hn, hs.trans (congrArg (fun z : ℂ => z • (Rg)) e)⟩
    rw [h0, Nat.cast_zero] at e
    have hb := FineCut.vacuum_scale_ne M c
    exact (mul_ne_zero (pow_ne_zero 2 hb) (Complex.ofReal_ne_zero.mpr hr.ne')) e
  · exact ⟨1, one_pos, hq, hall _ _⟩

end Corner

end SymPlGH.Evaluation.Odd.Record
