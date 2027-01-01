module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMulL
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegMulL
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The module law of the left leg of the chart of the host letters, twisted by the pin passage (Lemma 15.17)

Lemma 15.17 (the left leg acts by the left action on `S` at the matching cut),
Lemma 15.17 (one position at both ends of a letter), Lemma 15.16.

* `BimCat.cutPairIncl_comp_ract`, `jHostChartW_ract`, `jHostChartW_cutR`: the chart of the host letters on the wire
  twin is fixed by the right action of the position of the cell (the pad lies in the two-sided cut);
* `cellLegL_jHostChartW_mul`: **the left module law of its left leg at the map level**,
  `(μ ▷ W) l = α (H ◁ l) l` (the cut on `W` absorbed by the chart lying in the cut);
* `cellMidL_legL_mul_twisted`, `jHostChartW_cellMidL_mul_twisted`: read at the copied point pair, the left leg
  multiplies by the product read there, twisted by the passage `Q` of the copied point through the word of the leg:
  `Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ(d | b, b') L_d`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- **The inclusion of the cut pair is fixed by the right action of the cut**: its range is the two-sided cut
(`cutPairIncl_range`), on which the right action of the idempotent `z` is the identity. -/
theorem cutPairIncl_comp_ract :
    cutPairIncl z hz W hidem hstar ≫ ract (centralUnit z hz) (W ⊗ dualObj W) = cutPairIncl z hz W hidem hstar := by
  have h1 : cutPairIncl z hz W hidem hstar = cutPairIncl z hz W hidem hstar ≫
      (lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W)) := by
    rw [← cutPairIncl_range, ← Category.assoc, cutPairIncl_iso, Category.id_comp]
  have h2 : (lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W)) ≫
      ract (centralUnit z hz) (W ⊗ dualObj W) =
        lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W) := by
    rw [Category.assoc, ract_comp, centralUnit_idem z hz hidem]
  calc cutPairIncl z hz W hidem hstar ≫ ract (centralUnit z hz) (W ⊗ dualObj W)
      = (cutPairIncl z hz W hidem hstar ≫ (lact (centralUnit z hz) (W ⊗ dualObj W) ≫
          ract (centralUnit z hz) (W ⊗ dualObj W))) ≫ ract (centralUnit z hz) (W ⊗ dualObj W) := by
        rw [← h1]
    _ = cutPairIncl z hz W hidem hstar ≫ (lact (centralUnit z hz) (W ⊗ dualObj W) ≫
          ract (centralUnit z hz) (W ⊗ dualObj W)) := by rw [Category.assoc, h2]
    _ = cutPairIncl z hz W hidem hstar := h1.symm

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.UReal Notation.WLY SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.eBY

/-- **The inclusion of the pad is fixed by the right action of the position of the cell**, in the spelling of the cell
(`BimCat.cutPairIncl_comp_ract` at the cut of the cell). -/
theorem padIncl_ract : (padInclY) ≫ ract (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) = (padInclY) :=
  BimCat.cutPairIncl_comp_ract (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

/-- **The chart of the host letters on the wire twin is fixed by the right action of the position of the cell on
`W Wᵛ`.** -/
theorem jHostChartW_ract : Y.jHostChartW.hom ≫ ract (PosEY) _ = Y.jHostChartW.hom := by
  apply InducedCategory.hom_ext
  change Y.jHostChartW.hom.hom ≫ (ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)).hom =
    Y.jHostChartW.hom.hom
  refine (congrArg (Y.jHostChartW.hom.hom ≫ ·) (ract_posE_letters Y)).trans ?_
  change ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY)) ≫
      ract (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) =
    (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫ Y.jHostChart ≫
      (padInclY)
  simp only [Category.assoc, padIncl_ract Y]

/-- **The chart of the host letters on the wire twin is cut at the output by the right action of the position of the
cell** (Section 15). -/
theorem jHostChartW_cutR : Y.jHostChartW ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartW := by
  apply InducedCategory.hom_ext
  exact jHostChartW_ract Y

/-- **The position of the cell on `W` is the left action of the closed arrow of the position.** -/
theorem cellPosL_eq_lact : cellPosL Y = (λ_ (cellW Y)).inv ≫ (cellPosAW Y ▷ cellW Y) ≫ (λ_ (cellW Y)).hom := by
  apply InducedCategory.hom_ext
  rfl

/-- **The left module law of the left leg of the chart of the host letters on the wire twin** (Lemma 15.17):
`(μ ▷ W) l = α (H ◁ l) l` for `l = cellLegL jHostChartW` and `μ = jHostMulW`. -/
theorem cellLegL_jHostChartW_mul :
    (Y.jHostMulW ▷ cellW Y) ≫ cellLegL Y Y.jHostChartW =
      (α_ (Y.jRealWord ⊗ Y.jRealWord) (Y.jRealWord ⊗ Y.jRealWord) (cellW Y)).hom ≫
        ((Y.jRealWord ⊗ Y.jRealWord) ◁ cellLegL Y Y.jHostChartW) ≫ cellLegL Y Y.jHostChartW := by
  have he := Chains.legL_lact_absorb (Y.jHostChartW) (cellCapWvW Y) (cellPosL Y) (cellPosAW Y)
    (jHostChartW_cutR Y) (cellPosL Y) (cellPosL_eq_lact Y)
  exact Chains.legL_mul_of_chart (Y.jHostChartW) (cellCapWvW Y) (cellPosL Y) (Y.jHostMulW)
    (jHostChartW_mul Y) he

set_option maxHeartbeats 660000 in
/-- **The module law of the left leg of a chart at the copied point pair, twisted by the pin passage**
(Lemma 15.17): from the map law `(μ ▷ W) l = α (H ◁ l) l`,
`Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ_(t₀)(d | b, b') L_d`, `Q` the cut of the passage of the copied point through
`H`. -/
theorem cellMidL_legL_mul_twisted {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    {μ : H ⊗ H ⟶ H} (hH : cellWireWords Y H) (hχ : χ.hom ∈ (EActY).actual) (hμ : μ.hom ∈ (EActY).actual)
    (hlaw : (μ ▷ cellW Y) ≫ cellLegL Y χ = (α_ H H (cellW Y)).hom ≫ (H ◁ cellLegL Y χ) ≫ cellLegL Y χ)
    (b b' : Fine.wordTy (YB) ((CBaseY) H)) :
    ∑ b₁, (cellPtRead Y).passCut H (cellPairPt S) (cellPairPt S) b₁ b •
        (cellMidL Y (cellLegL Y χ) b₁ * cellMidL Y (cellLegL Y χ) b') =
      ∑ d, pairReadAll Y μ (cellPairPt S, d) (cellPairPt S, (cellAppendEquiv Y H H).symm (b, b')) •
        cellMidL Y (cellLegL Y χ) d := by
  have k := (cellPtRead Y).cutLAct_mul_twisted (H := H) (W := cellW Y) hH
    (show (cellPtRead Y).wire (cellW Y) from rfl) (cellLegL_actual Y hχ) hμ hlaw (cellPairPt S)
    (cellPtRead_cut Y (cellLegL_actual Y hχ) (cellLegL_cut Y χ)) b b'
  have e : ∀ c, cellMidL Y (cellLegL Y χ) c =
      ((cellPtRead Y).cutLAct (cellLegL Y χ) (cellPairPt S) c).submatrix (cellWEquiv Y).symm
        (cellWEquiv Y).symm := fun c => rfl
  have e2 : ∀ c, cellMidL Y (cellLegL Y χ) c * cellMidL Y (cellLegL Y χ) b' =
      ((cellPtRead Y).cutLAct (cellLegL Y χ) (cellPairPt S) c *
        (cellPtRead Y).cutLAct (cellLegL Y χ) (cellPairPt S) b').submatrix (cellWEquiv Y).symm
        (cellWEquiv Y).symm := fun c => by
    rw [e, e]
    exact Matrix.submatrix_mul_equiv _ _ _ (cellWEquiv Y).symm _
  simp only [e2]
  ext x' x
  have k' := congrFun (congrFun k ((cellWEquiv Y).symm x')) ((cellWEquiv Y).symm x)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply] at k' ⊢
  exact k'

/-- **The module law of the left leg of the chart of the host letters at the copied point pair, twisted by the pin
passage** (Lemma 15.17): `Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ(d | b, b') L_d`, `μ = jHostMulRd`. -/
theorem jHostChartW_cellMidL_mul_twisted (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (hμ : Y.jHostMulW.hom ∈ (EActY).actual) (b b' : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) :
    ∑ b₁, (cellPtRead Y).passCut (Y.jRealWord ⊗ Y.jRealWord) (cellPairPt S) (cellPairPt S) b₁ b •
        (cellMidL Y (cellLegL Y Y.jHostChartW) b₁ * cellMidL Y (cellLegL Y Y.jHostChartW) b') =
      ∑ d, jHostMulRd Y d (b, b') • cellMidL Y (cellLegL Y Y.jHostChartW) d :=
  cellMidL_legL_mul_twisted Y (jRealWord_pair_wire Y) hχ hμ (cellLegL_jHostChartW_mul Y) b b'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
