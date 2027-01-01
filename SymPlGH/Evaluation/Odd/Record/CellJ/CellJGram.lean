module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Gram of the product of the comparison code at the cell (Lemma 15.17 and Section 13)

Lemma 15.17, Section 13 (the powers rule).

* `ReadWords.gram_proj_eq_range`, `ReadWords.gram_eq_smul_range`: in a dagger category where a Gram vanishes only at
  zero, the projection of a positive multiple
  of the Gram of a unital product on a range is the range, and an actual such Gram is a positive multiple of the range
  (the powers rule);
* `cellJMulScale_nat`, `cJMulCut_actual`: the scale `d_B k²` is a positive natural number and the product between
  the range projections at the cell is actual;
* `cJGram_cell`: **the Gram of the product between the range projections at the cell is a positive multiple of the
  range `J′`**.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
  SymPlGH.Decision.Spaces
open scoped ComplexOrder

without_info_trees
variable {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀] [MonoidalPreadditive C₀]
  [MonoidalLinear ℂ C₀]

/-- A product between the range projections is supported on the range. -/
theorem _root_.SymPlGH.Evaluation.Odd.Structure.RangeFrobenius.rangeMul_supp_one {H : C₀} {e : H ⟶ H}
    (he : e ≫ e = e) (r : H ⊗ H ⟶ H) : (e ⊗ₘ e) ≫ ((e ⊗ₘ e) ≫ r ≫ e) ≫ e = (e ⊗ₘ e) ≫ r ≫ e := by
  simp only [Category.assoc, he]
  rw [← Category.assoc (e ⊗ₘ e) (e ⊗ₘ e), tensorHom_comp_tensorHom, he]

/-- **The support of a Gram of a positive multiple of a projection**: for a product `v` on the range `e` with a unit
(`a v = e`), whose Gram `v^* v` is `c P` for a self-adjoint idempotent `P` with `c ≠ 0`, in a dagger category where a
Gram vanishes only at zero, `P = e`. -/
theorem gram_proj_eq_range (dg : MonoidalDagger C₀) (faithful : ∀ {X Y : C₀} (f : X ⟶ Y), f ≫ dg.adjoint f = 0 → f = 0)
    {H E : C₀} {e : H ⟶ H} {v : E ⟶ H} {a : H ⟶ E} {P : H ⟶ H} {c : ℂ} (hc : c ≠ 0) (hea : dg.adjoint e = e)
    (hve : v ≫ e = v) (hav : a ≫ v = e) (hP : P ≫ P = P) (hPa : dg.adjoint P = P)
    (hG : dg.adjoint v ≫ v = c • P) : P = e := by
  have hPv : P = c⁻¹ • (dg.adjoint v ≫ v) := by rw [hG, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hPe : P ≫ e = P := by rw [hPv, Linear.smul_comp, Category.assoc, hve]
  have hvP : v ≫ P = v := by
    have hg : (𝟙 H - P) ≫ dg.adjoint v = 0 := by
      apply faithful
      have h1 : dg.adjoint ((𝟙 H - P) ≫ dg.adjoint v) = v ≫ (𝟙 H - P) := by
        rw [dg.adjoint_comp, dg.adjoint_adjoint, map_sub, dg.adjoint_id, hPa]
      rw [h1]
      calc ((𝟙 H - P) ≫ dg.adjoint v) ≫ v ≫ (𝟙 H - P) = (𝟙 H - P) ≫ (dg.adjoint v ≫ v) ≫ (𝟙 H - P) := by
            simp only [Category.assoc]
        _ = 0 := by
            rw [hG, Linear.smul_comp, Preadditive.comp_sub, Category.comp_id, hP, sub_self, smul_zero,
              Limits.comp_zero]
    have h2 := congrArg dg.adjoint hg
    rw [dg.adjoint_comp, dg.adjoint_adjoint, map_sub, dg.adjoint_id, hPa, map_zero, Preadditive.comp_sub,
      Category.comp_id, sub_eq_zero] at h2
    exact h2.symm
  have heP : e ≫ P = e := by rw [← hav, Category.assoc, hvP]
  calc P = dg.adjoint P := hPa.symm
    _ = dg.adjoint (P ≫ e) := by rw [hPe]
    _ = e ≫ P := by rw [dg.adjoint_comp, hea, hPa]
    _ = e := heP

/-- A unit law with the scale of the product moved to the unit. -/
theorem unit_smul_whisker {C₁ : Type*} [Category C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear ℂ C₁]
    [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] {H E : C₁} {e : H ⟶ H} (u : 𝟙_ C₁ ⟶ E) (X : E ⊗ H ⟶ H) (s : ℂ)
    (h : (λ_ H).inv ≫ (u ▷ H) ≫ (s • X) = e) : (λ_ H).inv ≫ ((s • u) ▷ H) ≫ X = e := by
  rw [← h]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (dagger read (BimCat.bimMonoidalDagger (F := F)))}

/-- **The Gram of a unital product on a range is a positive multiple of the range** when it is actual, at whole finite
type (the powers rule, Section 13): its powers lie on finitely many rays, it is positive, so it is a positive multiple
of a projection, and the unit law and the faithfulness of the Gram make that projection the range. -/
theorem gram_eq_smul_range (finite : Chains.ActualFiniteRays act) {H E : Words read} {e : H ⟶ H} {v : E ⟶ H}
    {X : Words read} {a₁ : H ⟶ X} {a₂ : X ⟶ E} {s : E ⟶ E} (he : e ≫ e = e) (hea : (dagger read
      (BimCat.bimMonoidalDagger (F := F))).adjoint e = e)
    (hsupp : s ≫ v ≫ e = v) (hav' : a₁ ≫ a₂ ≫ v = e)
    (hact : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v ∈ act.actual) :
    ∃ r : ℝ, 0 < r ∧ (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v = (r : ℂ) • e := by
  have hve : v ≫ e = v := by rw [← hsupp, Category.assoc, Category.assoc, he]
  have hav : (a₁ ≫ a₂) ≫ v = e := by rw [Category.assoc]; exact hav'
  have hfin := finite_power_rays finite hact
  have hpsd : (wordMat ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)).PosSemidef := by
    rw [wordMat_comp, wordMat_adjoint]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  refine (Frames.powers_rule hpsd hfin).elim (fun h0 => ?_) (fun hex => hex.elim fun r hr => ?_)
  · refine ⟨1, one_pos, ?_⟩
    have hG0 : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v = 0 :=
      wordMat_injective (h0.trans (map_zero _).symm)
    have hJ : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v = 0 := by
      apply eq_zero_of_comp_adjoint
      rw [(dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint_adjoint]
      exact hG0
    have hJ' : v = 0 := by
      rw [← (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint_adjoint v, hJ, map_zero]
    rw [hG0, ← hav, hJ', Limits.comp_zero, smul_zero]
  · refine hr.2.elim fun Pm hPm => ?_
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    have hPmat : wordMat (((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)) =
        Pm := by
      rw [map_smul, hPm.2, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    have hG : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v =
        ((r : ℝ) : ℂ) • (((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)) := by
      rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have hP : (((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)) ≫
        (((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)) =
        ((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v) :=
      wordMat_injective (by rw [wordMat_comp, hPmat]; exact hPm.1.idempotent)
    have hPa : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint
        (((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v)) =
        ((r : ℝ) : ℂ)⁻¹ • ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint v ≫ v) :=
      wordMat_injective (by rw [wordMat_adjoint, hPmat]; exact hPm.1.hermitian)
    refine ⟨r, hr.1, ?_⟩
    rw [hG, gram_proj_eq_range (dagger read (BimCat.bimMonoidalDagger (F := F)))
      (fun f h => eq_zero_of_comp_adjoint f h) hr0 hea hve hav hP hPa hG]

end SymPlGH.Evaluation.Odd.Chains.ReadWords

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

/-- **The product between the range projections at the cell is actual.** -/
theorem cJMulCut_actual : (RawCut) ∈ (EActC).actual := by
  have hR := cJRange_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz
  exact (EActC).comp_mem (Detectors.Alpha.actual_tensorHom (EActC) hR hR) ((EActC).comp_mem
    (cJMulRaw_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer
      hVe hpe hVz) hR)

/-! ### The Gram of the product -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 210000 in
/-- **The Gram of the product between the range projections at the cell is a positive multiple of the range `J′`**
(Lemma 15.17: the serial powers of v v^* are actual, so by the powers rule it has one positive eigenvalue): the
Gram is actual, so its powers lie on finitely many rays at whole finite type, it is positive, so it is a positive
multiple of a projection (Section 13, the powers rule), and the unit law and the faithfulness of the Gram make that
projection `J′`. -/
theorem cJGram_cell (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hc : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ∃ r : ℝ, 0 < r ∧ (EDagC).adjoint (RawCut) ≫ (RawCut) = (r : ℂ) • (Rg) := by
  have hLr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hv
  have hLc := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hidem := cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hLr hLc
  have hact := cJMulCut_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz
  refine hc.elim fun _ h => ?_
  have hu := cJUnit_mul_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hLr hLc h.1 h.2
  exact ReadWords.gram_eq_smul_range (ExtC).finite hidem
    (cJRange_adjoint_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c hLr hLc)
    (RangeFrobenius.rangeMul_supp_one hidem _) (ReadWords.unit_smul_whisker _ _ (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) hu)
    ((EActC).comp_mem ((EActC).adjoint_mem hact) hact)

end Corner

end SymPlGH.Evaluation.Odd.Record
