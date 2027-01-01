module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the wire twin lands in the cut, and its right leg at the cell (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Section 15
(the pad `S Sᵛ` in `W Wᵛ`).

* `BimCat.cutPairIncl_comp_lact`: the inclusion of the cut pair `S Sᵛ → W Wᵛ` is fixed by the left action of the
  cut (its range is the two-sided cut);
* `jHostChartW_lact`, `realize_jHostChartW_lact`: the chart of the host letters on the wire twin, and its realization,
  are fixed by the left action of the position of the cell on `W Wᵛ` (the pad lies in the cut);
* `jHostChartW_cut`: the same as an equation of maps of words, cut by the closed arrow of the position;
* `cellMidR_legR_jHostChartW`: **its right leg, cut to the copied point pair past `Wᵛ`, is
  `R_(t, a) = B_(t₀ t) B_(t₀ t) X_a B_(t₀ t)`**, `X` the chart at the copied point pair with its first letter turned
  (`hχ`: the chart is actual, `jHostChartW_actual`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- **The inclusion of the cut pair is fixed by the left action of the cut**: its range is the two-sided cut
(`cutPairIncl_range`), on which the left action of the idempotent `z` is the identity. -/
theorem cutPairIncl_comp_lact :
    cutPairIncl z hz W hidem hstar ≫ lact (centralUnit z hz) (W ⊗ dualObj W) = cutPairIncl z hz W hidem hstar := by
  have h1 : cutPairIncl z hz W hidem hstar = cutPairIncl z hz W hidem hstar ≫
      (lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W)) := by
    rw [← cutPairIncl_range, ← Category.assoc, cutPairIncl_iso, Category.id_comp]
  have h2 : (lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W)) ≫
      lact (centralUnit z hz) (W ⊗ dualObj W) =
        lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W) := by
    rw [Category.assoc, ← lact_ract, ← Category.assoc, lact_comp, centralUnit_idem z hz hidem]
  calc cutPairIncl z hz W hidem hstar ≫ lact (centralUnit z hz) (W ⊗ dualObj W)
      = (cutPairIncl z hz W hidem hstar ≫ (lact (centralUnit z hz) (W ⊗ dualObj W) ≫
          ract (centralUnit z hz) (W ⊗ dualObj W))) ≫ lact (centralUnit z hz) (W ⊗ dualObj W) := by
        rw [← h1]
    _ = cutPairIncl z hz W hidem hstar ≫ (lact (centralUnit z hz) (W ⊗ dualObj W) ≫
          ract (centralUnit z hz) (W ⊗ dualObj W)) := by rw [Category.assoc, h2]
    _ = cutPairIncl z hz W hidem hstar := h1.symm

end SymPlGH.Evaluation.Odd.Chains.BimCat
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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

/-- **The inclusion of the pad is fixed by the left action of the position of the cell**, in the spelling of the cell
(`BimCat.cutPairIncl_comp_lact` at the cut of the cell). -/
theorem padIncl_lact : (padInclY) ≫ lact (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) = (padInclY) :=
  BimCat.cutPairIncl_comp_lact (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

/-- **The chart of the host letters on the wire twin is fixed by the position of the cell on `W Wᵛ`.** -/
theorem jHostChartW_lact : Y.jHostChartW.hom ≫ lact (PosEY) _ = Y.jHostChartW.hom := by
  apply InducedCategory.hom_ext
  change Y.jHostChartW.hom.hom ≫ (lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)).hom =
    Y.jHostChartW.hom.hom
  refine (congrArg (Y.jHostChartW.hom.hom ≫ ·) (lact_posE_letters Y)).trans ?_
  change ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY)) ≫
      lact (eBY) ((WLY) ⊗ BimCat.dualObj (WLY)) =
    (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫ Y.jHostChart ≫
      (padInclY)
  simp only [Category.assoc, padIncl_lact Y]

/-- **The chart of the host letters on the wire twin is cut at the output by the left action of the position of the
cell** (Section 15): the pad `S Sᵛ` lies in the two-sided cut of `W Wᵛ` (`jHostChartW_lact`). -/
theorem jHostChartW_cut : Y.jHostChartW = Y.jHostChartW ≫ (λ_ (cellW Y ⊗ cellWv Y)).inv ≫
    (cellPosAW Y ▷ (cellW Y ⊗ cellWv Y)) ≫ (λ_ (cellW Y ⊗ cellWv Y)).hom := by
  apply InducedCategory.hom_ext
  exact (jHostChartW_lact Y).symm

/-- **The realization of the chart of the host letters on the wire twin is fixed by the position of the cell**: the
premise `hzχ` of `cellMidR_legR_of_cut` at `χ = jHostChartW`. -/
theorem realize_jHostChartW_lact :
    (AlphY).realize Y.jHostChartW.hom ≫ lact (PosEY) _ = (AlphY).realize Y.jHostChartW.hom :=
  ((AlphY).realize_comp_lact Y.jHostChartW.hom (PosEY)).symm.trans
    (congrArg (AlphY).realize (jHostChartW_lact Y))

/-- **The right leg of the chart of the host letters on the wire twin, cut to the copied point pair past `Wᵛ`**
(Lemma 15.17): `R_(t, a) = B_(t₀ t) B_(t₀ t) X_a B_(t₀ t)`. -/
theorem cellMidR_legR_jHostChartW (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) :
    cellMidR Y (cellLegR Y Y.jHostChartW) (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y Y.jHostChartW a * cellWvPinBlock Y (cellPairPt S) t)) :=
  cellMidR_legR_of_cut Y hχ (realize_jHostChartW_lact Y) t a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
