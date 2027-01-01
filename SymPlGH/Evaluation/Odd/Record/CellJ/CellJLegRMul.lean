module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegMul
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMul
public import SymPlGH.Evaluation.Odd.Chains.ChartMulConj
public import SymPlGH.Evaluation.Odd.Codes.PinLegSupportMul
public import SymPlGH.Evaluation.Odd.Codes.PinLegSupportLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The module law of the right leg of the chart of the host letters (Lemma 15.17)

Lemma 15.17 (the right leg acts by the right action on `Sᵛ` at the matching cut),
Lemma 15.16 (the chart is an algebra map), Section 15.

* `jHostMulW`: the product of the host on the wire twin of the two probes (`μ_C` conjugated by the realizations,
  scaled by `c_S`); `jHostChartW_mul`: **the chart on the wire twin carries it to the product of `W Wᵛ`**
  (`jHostChart_mul`, the pad inclusion multiplicative, the realizations isometric);
* `cellLegR_jHostChartW_mul`: the right module law of its right leg at the map level (the cut on `Wᵛ` absorbed by the
  chart lying in the cut);
* `cellMidR_legR_mul`: the module law of the cut right leg of a chart landing in the cut, read at the points, with the
  product read at the copied point pair;
* `jHostChartW_pinMod`, `jHostChartW_supportLeg_mul`: **the premise `hmod` of `supportLeg_mul_of_pins` and the module
  law of the leg `R̂` at the copied point pair.**
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.EDagY Notation.CrossEY Notation.MuCY Notation.UReal Notation.WLY Notation.cSY
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY

/-- **The product of the host on the wire twin of the two probes**: the adjoints of the realizations of the probes,
the twisted product `μ_C` of the host scaled by `c_S`, and the realizations. -/
def jHostMulW : (Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord) ⟶ Y.jRealWord ⊗ Y.jRealWord :=
  InducedCategory.homMk (InducedCategory.homMk
    (((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ⊗ₘ
        (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom)) ≫
      ((cSY) • (MuCY).hom) ≫ (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom)))

/-- **The chart of the host letters followed by the pad inclusion carries `μ_C` to the product of `W.dualEnd c_S`.** -/
theorem jHostChartPad_mul :
    ((Y.jHostChart ≫ (padInclY)) ⊗ₘ (Y.jHostChart ≫ (padInclY))) ≫ ((WLY).dualEnd (cSY)).mul =
      (MuCY).hom ≫ Y.jHostChart ≫ (padInclY) := by
  have hI := BimCat.pairIncl_mul _ (BimCat.cutι_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) (cSY)
  have hg := jHostChart_mul Y
  have a := endMul_comp_of_mul (A := BimCat.cutEnd (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (cSY)) (E := (WLY).dualEnd (cSY))
    Y.jHostChart (padInclY) hg hI
  exact a

/-- The realization of a probe is an isometry, read in the bimodules. -/
theorem uReal_incl_iso_hom (b : Bool) :
    ((UReal) b).toReal.incl.hom ≫ BimCat.adj ((UReal) b).toReal.incl.hom = 𝟙 _ :=
  congrArg (fun f => f.hom) ((UReal) b).toReal.incl_iso

/-- **The chart of the host letters on the wire twin is multiplicative, read in the bimodules.** -/
theorem jHostChartW_mul_bim :
    (((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY)) ⊗ₘ
      ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY))) ≫
      (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ ((WLY).dualEv ▷ BimCat.dualObj (WLY))) ≫
      ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
    (((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ⊗ₘ
        (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom)) ≫
      ((cSY) • (MuCY).hom) ≫ (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom)) ≫
      (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY) := by
  have hc : (cSY) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hostAnchor_scale_ne Y))
  have hm : (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ ((WLY).dualEv ▷ BimCat.dualObj (WLY))) ≫ ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
        (cSY) • ((WLY).dualEnd (cSY)).mul := by
    simp only [EndAlgebra.mul, BimCat.dualEnd, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    exact (smul_inv_smul₀ hc _).symm
  have hiso : (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom) ≫
      (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) = 𝟙 _ :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (· ⊗ₘ ·) (uReal_incl_iso_hom Y true) (uReal_incl_iso_hom Y false)).trans
        (MonoidalCategory.id_tensorHom_id _ _))
  have a := Chains.chart_mul_conj _ _ _ _ _ _ _ hiso hm (jHostChartPad_mul Y)
  exact a

/-- **The chart of the host letters on the wire twin is multiplicative** (Lemma 15.16): it carries the
product `jHostMulW` of the wire twin to the product of `W Wᵛ` contracting the adjacent `Wᵛ W`. -/
theorem jHostChartW_mul :
    (Y.jHostChartW ⊗ₘ Y.jHostChartW) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).hom ≫
        (cellW Y ◁ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv) ≫ (cellW Y ◁ (cellCapWvW Y ▷ cellWv Y)) ≫
        (cellW Y ◁ (λ_ (cellWv Y)).hom) = Y.jHostMulW ≫ Y.jHostChartW := by
  have hcap : ((EDagY).adjoint (ExtCY).cup).hom = (WLY).dualEv := by
    change BimCat.adj (𝟙 _ ≫ BimCat.adj (WLY).dualEv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id, BimCat.adj_adj_host]
  have key : ∀ e, e = (WLY).dualEv →
      (((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
          Y.jHostChart ≫ (padInclY)) ⊗ₘ
        ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
          Y.jHostChart ≫ (padInclY))) ≫
        (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
        ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
        ((WLY) ◁ (e ▷ BimCat.dualObj (WLY))) ≫
        ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
      (((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ⊗ₘ
          (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom)) ≫
        ((cSY) • (MuCY).hom) ≫ (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom)) ≫
        (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
          Y.jHostChart ≫ (padInclY) := by
    rintro e rfl
    exact jHostChartW_mul_bim Y
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  exact key ((EDagY).adjoint (ExtCY).cup).hom hcap

/-- **The position of the cell on `Wᵛ` is the right action of the closed arrow of the position.** -/
theorem cellPosR_eq_ract : cellPosR Y = (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom := by
  apply InducedCategory.hom_ext
  rfl

/-- **The right module law of the right leg of the chart of the host letters on the wire twin** (Lemma 15.17):
`(r ▷ H) r = α (Wᵛ ◁ μ) r` for `r = cellLegR jHostChartW` and `μ = jHostMulW`. -/
theorem cellLegR_jHostChartW_mul :
    (cellLegR Y Y.jHostChartW ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫ cellLegR Y Y.jHostChartW =
      (α_ (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        (cellWv Y ◁ Y.jHostMulW) ≫ cellLegR Y Y.jHostChartW := by
  have he := Chains.legR_ract_absorb (Y.jHostChartW) (cellCapWvW Y) (cellPosR Y) (cellPosAW Y)
    (jHostChartW_cut Y).symm (cellPosR Y) (cellPosR_eq_ract Y)
  exact Chains.legR_mul_of_chart (Y.jHostChartW) (cellCapWvW Y) (cellPosR Y) (Y.jHostMulW)
    (jHostChartW_mul Y) he

/-- The wire twin of the two probes is a word of the letters `W`, `Wᵛ`. -/
theorem jRealWord_pair_wire : cellWireWords Y (Y.jRealWord ⊗ Y.jRealWord) := jHostWire_wire Y

set_option maxHeartbeats 220000 in
/-- **The module law of the cut right leg of a chart landing in the cut** (Lemma 15.17): from the map law
`(r ▷ H) r = α (Wᵛ ◁ μ) r`, `R_(t, a') R_(t, a) = Σ_c μ_(t₀)(c | a, a') R_(t, c)`, the product read at `t₀`. -/
theorem cellMidR_legR_mul {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    {μ : H ⊗ H ⟶ H} (hH : cellWireWords Y H) (hχ : χ.hom ∈ (EActY).actual)
    (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom) (hμ : μ.hom ∈ (EActY).actual)
    (hlaw : (cellLegR Y χ ▷ H) ≫ cellLegR Y χ = (α_ (cellWv Y) H H).hom ≫ (cellWv Y ◁ μ) ≫ cellLegR Y χ)
    (t : oneSlotPt S) (a a' : Fine.wordTy (YB) ((CBaseY) H)) :
    cellMidR Y (cellLegR Y χ) (t, a') * cellMidR Y (cellLegR Y χ) (t, a) =
      ∑ c, pairReadAll Y μ (cellPairPt S, c) (cellPairPt S, (cellAppendEquiv Y H H).symm (a, a')) •
        cellMidR Y (cellLegR Y χ) (t, c) := by
  have hmag := cellPtRead_pass_Wv_magic Y
  have hQ : ∀ s, (cellPtRead Y).passCut (cellWv Y) s t = passageBlock ((cellPtRead Y).pass (cellWv Y)) s t :=
    fun s => (cellPtRead Y).passCut_eq_passageBlock hmag s t
  have hidem : (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t * (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t =
      (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t := by
    exact (congrArg₂ (· * ·) (hQ (cellPairPt S)) (hQ (cellPairPt S))).trans
      ((hmag.idempotent _ _).eq.trans (hQ (cellPairPt S)).symm)
  have hcol : ∀ s, s ≠ cellPairPt S → (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t *
      (cellPtRead Y).passCut (cellWv Y) s t = 0 := fun s hs => by
    have h1 := hmag.columnProduct t (cellPairPt S) s
    split_ifs at h1 with h
    · exact absurd h (Ne.symm hs)
    · exact (congrArg₂ (· * ·) (hQ (cellPairPt S)) (hQ s)).trans h1
  have k := (cellPtRead Y).cutRAct_legR_mul_of_support (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hH hχ
    (cellCapWvW_actual Y) ((EActY).leftUnitor_mem _) (cellPosR_actual Y) hμ (Equiv.refl (Fin q × Unit))
    (cellPairPt S) () (fun _ => rfl)
    (fun s s' o v => (cellPtRead_rd_capWvW Y s s' o v).trans (if_congr Iff.rfl rfl rfl)) (cellPtRead_rd_leftUnitor_Wv Y)
    (cellPtRead_rd_posR Y) (cellPtRead_cut Y hχ hzχ) hlaw t hidem hcol a a'
  have e : ∀ c, cellMidR Y (cellLegR Y χ) (t, c) =
      ((cellPtRead Y).cutRAct (cellLegR Y χ) (cellPairPt S) (t, c)).submatrix
        (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm := fun c => rfl
  rw [e, e]
  refine (Matrix.submatrix_mul_equiv _ _ _ (cellWireLetterEquiv Y true).symm _).trans ?_
  refine (congrArg (fun N => Matrix.submatrix N (cellWireLetterEquiv Y true).symm
    (cellWireLetterEquiv Y true).symm) k).trans ?_
  ext y' y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rfl

/-- **The product of the wire twin read at the copied point pair**: `μ(c | a, a') = μ_(t₀)(c | a a')`. -/
def jHostMulRd : Matrix (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)))
    (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
      Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) ℂ :=
  fun c p => pairReadAll Y Y.jHostMulW (cellPairPt S, c)
    (cellPairPt S, (cellAppendEquiv Y (Y.jRealWord ⊗ Y.jRealWord) (Y.jRealWord ⊗ Y.jRealWord)).symm p)

/-- **The module law of the right leg of the chart of the host letters at every pin**, in the form of the premise
`hmod` of `supportLeg_mul_of_pins`: `B_s X_(a') B_s B_s X_a B_s = Σ_c μ(c | a, a') B_s X_c B_s`, `B_s` the block of the
passage of the pins through `Wᵛ` at `(t₀, s)`, `X` the chart at `t₀`, `μ` the product of the wire twin read at `t₀`. -/
theorem jHostChartW_pinMod (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (hμ : Y.jHostMulW.hom ∈ (EActY).actual)
    (s : oneSlotPt S) (a a' : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) :
    passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a' *
        passageBlock (cellWvB Y) (cellPairPt S) s *
      (passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a *
        passageBlock (cellWvB Y) (cellPairPt S) s) =
      ∑ c, jHostMulRd Y c (a, a') •
        (passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW c *
          passageBlock (cellWvB Y) (cellPairPt S) s) := by
  have hB : ∀ c, passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW c *
      passageBlock (cellWvB Y) (cellPairPt S) s = cellMidR Y (cellLegR Y Y.jHostChartW) (s, c) := fun c => by
    have hP := (cellWvB_magic Y).idempotent (cellPairPt S) s
    rw [cellWvB_block] at hP
    rw [cellMidR_legR_of_cut Y hχ (realize_jHostChartW_lact Y) s c, cellWvB_block]
    simp only [← Matrix.mul_assoc, hP.eq]
  simp only [hB]
  exact cellMidR_legR_mul Y (jRealWord_pair_wire Y) hχ (realize_jHostChartW_lact Y) hμ
    (cellLegR_jHostChartW_mul Y) s a a'

/-- **The module law of the right leg of the chart of the host letters at the copied point pair** (Lemma 15.17):
`R̂_(a') R̂_a = Σ_c μ(c | a, a') R̂_c`, `R̂ = supportLeg` of the chart at `t₀`. -/
theorem jHostChartW_supportLeg_mul (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (hμ : Y.jHostMulW.hom ∈ (EActY).actual) (a a' : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) :
    supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a' *
        supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a =
      ∑ c, jHostMulRd Y c (a, a') • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) c :=
  supportLeg_mul_of_pins (cellWvB Y) (cellWvB_magic Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW)
    (jHostMulRd Y) (fun s a a' => jHostChartW_pinMod Y hχ hμ s a a') a a'

/-- **The unit law of the right leg at the copied point pair** (Lemmas 15.17 and 15.16): when the chart read at the
copied point pair carries `η` to `c ≠ 0` times the coordinate pairing, and to zero at the other points,
`Σ_a c⁻¹ η(a) R̂_a = 1` (the premise of `supportLeg_unit` from the unit law of the cut leg). -/
theorem cellLegR_supportLeg_unit {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (η : Fine.wordTy (YB) ((CBaseY) H) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hχu : ∀ (x' z : Fin q × Unit),
      ∑ b, η b * pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, b) =
        if z = x' then c else 0)
    (hχ0 : ∀ s, s ≠ cellPairPt S → ∀ w, ∑ b, η b * pairReadAll Y χ (s, w) (s, b) = 0) :
    ∑ a, (c⁻¹ * η a) • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y χ) a = 1 := by
  refine supportLeg_unit (cellWvB Y) (cellWvB_magic Y) (cellPairPt S) (cellLegRChart Y χ) _ fun s => ?_
  have hP := (cellWvB_magic Y).idempotent (cellPairPt S) s
  rw [cellWvB_block] at hP
  have hB : ∀ a, passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y χ a *
      passageBlock (cellWvB Y) (cellPairPt S) s = cellMidR Y (cellLegR Y χ) (s, a) := fun a => by
    rw [cellMidR_legR_of_cut Y hχ hzχ s a, cellWvB_block]
    simp only [← Matrix.mul_assoc, hP.eq]
  have hU := sum_smul_cellMidR_legR_block Y hχ η c hχu hχ0 s
  have hU' : ∑ a, η a • cellMidR Y (cellLegR Y χ) (s, a) = c • passageBlock (cellWvB Y) (cellPairPt S) s := hU
  calc passageBlock (cellWvB Y) (cellPairPt S) s * (∑ a, (c⁻¹ * η a) • cellLegRChart Y χ a) *
        passageBlock (cellWvB Y) (cellPairPt S) s
      = c⁻¹ • ∑ a, η a • (passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y χ a *
          passageBlock (cellWvB Y) (cellPairPt S) s) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = passageBlock (cellWvB Y) (cellPairPt S) s := by
        simp only [hB]
        rw [hU', smul_smul, inv_mul_cancel₀ hc, one_smul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
