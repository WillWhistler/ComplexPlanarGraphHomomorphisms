module

public import SymPlGH.Paper.Section15BundlesStringMapsNatural
public import SymPlGH.Paper.Section15StepsBundlesPairYB
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore

/-!
# Section 15.11, Lemma 15.57: the bundles pass the anchored maps of strings of legs

The lift `X^♮` of every bundle `X̲` (Lemma 15.57) is a lift of an object of grade zero at the place of `𝒪` with the
passages of Lemma 15.39, so it satisfies the projection rule (L4) (`rule_L4_shore`) and the anchor rule (L5)
(`Corner.bothSides_rule_L5`, the unit of the host being transparent for the fine classes, (7d)):

* `BundleData.rule_L4`, `BundleData.rule_L5`: the rules (L4) and (L5) for the lift of a bundle;
* `BundleData.anchorRule_of_anchored`: the lift carries every anchored map of strings (`AnchoredStringMap`);
* `bundlePassB_natural_of_anchored`: the passage `R̲_{X,T}` of the bundle through a string of legs is natural for every
  map `f : T → T'` of the carriers of the coarse codes whose padding `1 ⊗ f` is anchored.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (lxfer : LocalToFine D period M.X hl hr)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

include lxfer in
/-- **(L4) for the lift of a bundle**: the lift carries every realisable idempotent of `𝒪 ⊗ T` commuting with the
two actions. -/
theorem BundleData.rule_L4 : rule_L4 B.base :=
  rule_L4_shore lxfer xfer roots conj keep positive hpc B.base

include lxfer in
/-- **(L5) for the lift of a bundle**: the anchor rule at the passages of Lemma 15.39. -/
theorem BundleData.rule_L5 : rule_L5 B.base :=
  Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc B.base

include lxfer in
/-- **The lift of a bundle carries every anchored map of strings** whose anchor it passes unchanged. -/
theorem BundleData.anchorRule_of_anchored {T T' : List Bool}
    {f : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T')
      (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ}
    {o : Option (Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
      (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ)}
    (hf : AnchoredStringMap M T T' f o)
    (hp : ∀ g₀, o = some g₀ → LiftPassesUnchanged B.base T g₀ ∧ LiftPassesUnchanged B.base T' (f * g₀)) :
    anchorRule B.base T T' f :=
  anchorRule_of_anchoredStringMap B.base (B.rule_L4 lxfer) (B.rule_L5 lxfer) hf hp

include lxfer in
/-- **Lemma 15.57, the passage of a bundle through a string of legs is natural for the anchored maps of strings**:
for a map `f : T → T'` of the carriers of the coarse codes whose padding `1 ⊗ f` is anchored,
`R̲_{X,T'} (1 ⊗ f) = (f ⊗ 1) R̲_{X,T}`. -/
theorem bundlePassB_natural_of_anchored {T T' : List Bool} {f : Matrix (strType q T') (strType q T) ℂ}
    (hf : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)
    {o : Option (Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
      (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ)}
    (ha : AnchoredStringMap M T T'
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort) (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) ⊗ₖ f) o)
    (hp : ∀ g₀, o = some g₀ → LiftPassesUnchanged B.base T g₀ ∧ LiftPassesUnchanged B.base T'
      (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort) (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) ⊗ₖ f) *
        g₀)) :
    bundlePassB M xfer roots conj keep positive d B T' * ((1 : Matrix B.L B.L ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundlePassB M xfer roots conj keep positive d B T :=
  bundlePass_natural_of_anchor B.base hf (B.anchorRule_of_anchored lxfer ha hp)

end SymPlGH.Paper.Section15Steps
