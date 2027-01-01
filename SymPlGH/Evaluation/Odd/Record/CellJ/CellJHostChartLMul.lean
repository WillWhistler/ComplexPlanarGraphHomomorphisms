module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the probes is multiplicative, as a map of words (Lemma 15.16)

Lemma 15.16 (the chart is an algebra map from the fine host), Section 15, Lemma 15.17 (the product of the middle pair
`W Wᵛ`).

* `jHostChartL_mul_bim`, `jHostChartL_mul`: **the chart of the host letters on the word of the two probes carries
  the twisted product of the host, scaled by `c_S`, to the product of `W Wᵛ` contracting the adjacent `Wᵛ W`**
  (`jHostChartPad_mul`, the product of `W.dualEnd c_S` written through the evaluation of `W`).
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


/-- **The chart of the host letters on the pad, included into `W Wᵛ`, is multiplicative, read in the bimodules**:
it carries `c_S μ_C` to the product of `W Wᵛ` contracting the adjacent `Wᵛ W`. -/
theorem jHostChartL_mul_bim :
    ((Y.jHostChart ≫ (padInclY)) ⊗ₘ (Y.jHostChart ≫ (padInclY))) ≫
      (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ ((WLY).dualEv ▷ BimCat.dualObj (WLY))) ≫
      ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
    ((cSY) • (MuCY).hom) ≫ Y.jHostChart ≫ (padInclY) := by
  have hc : (cSY) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hostAnchor_scale_ne Y))
  have hm : (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ ((WLY).dualEv ▷ BimCat.dualObj (WLY))) ≫ ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
        (cSY) • ((WLY).dualEnd (cSY)).mul := by
    simp only [EndAlgebra.mul, BimCat.dualEnd, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    exact (smul_inv_smul₀ hc _).symm
  have a := Chains.chart_mul_conj (𝟙 _) (𝟙 _) (Y.jHostChart ≫ (padInclY)) (MuCY).hom _ _ (cSY)
    (Category.comp_id _) hm (jHostChartPad_mul Y)
  simpa only [Category.id_comp, Category.comp_id, MonoidalCategory.id_tensorHom_id] using a

/-- The scaled twisted product of the host on the word of the two probes, as a map of words. -/
def jHostMulL : Y.probeWord ⊗ Y.probeWord ⟶ Y.probeWord :=
  InducedCategory.homMk (InducedCategory.homMk ((cSY) • (MuCY).hom))

set_option maxHeartbeats 2000000 in
/-- **The chart of the host letters on the word of the two probes is multiplicative** (Lemma 15.16): it
carries the scaled twisted product `jHostMulL` to the product of `W Wᵛ` contracting the adjacent `Wᵛ W`. -/
theorem jHostChartL_mul :
    (Y.jHostChartL ⊗ₘ Y.jHostChartL) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).hom ≫
        (cellW Y ◁ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv) ≫ (cellW Y ◁ (cellCapWvW Y ▷ cellWv Y)) ≫
        (cellW Y ◁ (λ_ (cellWv Y)).hom) = Y.jHostMulL ≫ Y.jHostChartL := by
  have hcap : ((EDagY).adjoint (ExtCY).cup).hom = (WLY).dualEv := by
    change BimCat.adj (𝟙 _ ≫ BimCat.adj (WLY).dualEv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id, BimCat.adj_adj_host]
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  change ((Y.jHostChart ≫ (padInclY)) ⊗ₘ (Y.jHostChart ≫ (padInclY))) ≫
      (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ (((EDagY).adjoint (ExtCY).cup).hom ▷ BimCat.dualObj (WLY))) ≫
      ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) =
    ((cSY) • (MuCY).hom) ≫ Y.jHostChart ≫ (padInclY)
  rw [hcap]
  exact jHostChartL_mul_bim Y

open scoped Notation.MP

/-- **The scaled twisted product on the word of the two probes is `c_S` times the product of the host.** -/
theorem jHostMulL_eq : Y.jHostMulL = (cSY) • (MP) := rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
