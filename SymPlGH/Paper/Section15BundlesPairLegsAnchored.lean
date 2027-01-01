module

public import SymPlGH.Paper.Section15BundlesPairHatActs
public import SymPlGH.Paper.Section15BundlesStringMapsRules

/-!
# Section 15.11, Lemma 15.57: the bundle passing the coarse numbers and a string carries the anchored maps

For an anchored map of strings `f : 𝒪 ⊗ T → 𝒪 ⊗ T'` (`AnchoredStringMap`) that is also a map of the carriers of
the coarse codes, the lift of a bundle at the first numbers of `𝒪 ⊗ 𝒪` carries `f̂ = 1 ⊗ f` by the projection rule
(L4) or, given an anchor at `𝒪 ⊗ 𝒪` which the lift passes unchanged with `f̂` applied, the anchor rule (L5) at the
place of the first numbers (`BundleData.first_anchorRule_pairHat`); so the passage of the bundle through the coarse
numbers and then the string commutes with `f` (`bundlePairLegs_natural_of_anchored`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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

theorem pairHat_mul {Y Y' Y'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y'']
    [DecidableEq Y''] (f : Matrix ((shoreFamily M).Tup bundleSort × Y'') ((shoreFamily M).Tup bundleSort × Y') ℂ)
    (g : Matrix ((shoreFamily M).Tup bundleSort × Y') ((shoreFamily M).Tup bundleSort × Y) ℂ) :
    pairHat bundleSort f * pairHat bundleSort g = pairHat bundleSort (f * g) := by
  rw [pairHat_eq, pairHat_eq, pairHat_eq, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

include lxfer in
/-- **The lift of a bundle at the first numbers carries `f̂ = 1 ⊗ f`** for an anchored map `f` of the carriers of the
coarse codes: by (L4) for an idempotent, by (L5) at the place of the first numbers for an anchored map, given an
anchor of `𝒪 ⊗ 𝒪` commuting with the two actions which the lift passes unchanged with `f̂` applied. -/
theorem BundleData.first_anchorRule_pairHat {T T' : List Bool}
    {f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ}
    {o : Option (Matrix ((shoreFamily M).Tup bundleSort × strType q T) ((shoreFamily M).Tup bundleSort) ℂ)}
    (hf : AnchoredStringMap M T T' f o)
    (hc : CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T))
      ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T')) f)
    (hp : ∀ g₀, o = some g₀ → ∃ g : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T)
        ((shoreFamily M).Tup bundleSort4) ℂ,
      (∀ η, g * listLeft (shoreFamily M) bundleSort4 η = adjLeft (shoreFamily M) bundleSort4 η * g) ∧
      (∀ η, g * listRight (shoreFamily M) bundleSort4 η =
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η * g) ∧
      pairHat bundleSort f * g ≠ 0 ∧
      LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) T g ∧
      LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) T' (pairHat bundleSort f * g)) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B) T T' (pairHat bundleSort f) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  cases hf with
  | idem E hre hi ha =>
    exact rule_L4_shore lxfer xfer roots conj keep positive (pairPlace₁ M hpc) _ T (pairHat bundleSort E)
      (pairHat_realisable xfer positive hre) (by rw [pairHat_mul, hi]) (pairHat_actsCommute hM ha hc)
  | anchored f g₀ hre ha _ _ _ =>
    obtain ⟨g, hgl, hgr, hne, hp1, hp2⟩ := hp g₀ rfl
    exact (Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d (pairPlace₁ M hpc) _ T T'
      (pairHat bundleSort f) g (pairHat_realisable xfer positive hre) (pairHat_actsCommute hM ha hc) hgl hgr hne hp1
      hp2).1

include lxfer in
/-- **Lemma 15.57, the bundle passing the coarse numbers and then a string commutes with the anchored maps of the
carriers of the coarse codes.** -/
theorem bundlePairLegs_natural_of_anchored {T T' : List Bool}
    {f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ}
    {o : Option (Matrix ((shoreFamily M).Tup bundleSort × strType q T) ((shoreFamily M).Tup bundleSort) ℂ)}
    (hf : AnchoredStringMap M T T' f o)
    (hc : CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T))
      ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T')) f)
    (hp : ∀ g₀, o = some g₀ → ∃ g : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T)
        ((shoreFamily M).Tup bundleSort4) ℂ,
      (∀ η, g * listLeft (shoreFamily M) bundleSort4 η = adjLeft (shoreFamily M) bundleSort4 η * g) ∧
      (∀ η, g * listRight (shoreFamily M) bundleSort4 η =
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η * g) ∧
      pairHat bundleSort f * g ≠ 0 ∧
      LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) T g ∧
      LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) T' (pairHat bundleSort f * g)) :
    bundlePairLegsPass M xfer roots conj keep positive d B T' * ((1 : Matrix B.L B.L ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundlePairLegsPass M xfer roots conj keep positive d B T :=
  bundlePairLegs_natural M xfer roots conj keep positive d B f (B.first_anchorRule_pairHat lxfer hf hc hp)

/-- **The padded anchor commutes with the two actions of `𝒪 ⊗ 𝒪`**: for an anchor `G 𝗂` with `G : 𝒪 ⊗ ∅ → 𝒪 ⊗ T` a map
commuting with the two actions of `𝒪` and of the carriers of the coarse codes, and `𝗂 : 𝒪 → 𝒪 ⊗ ∅` the insertion,
`Ĝ 𝗂₄` commutes with the actions of `𝒪 ⊗ 𝒪`. -/
theorem padAnchor_comm {T : List Bool}
    {G : Matrix ((shoreFamily M).Tup bundleSort × strType q T) ((shoreFamily M).Tup bundleSort × strType q []) ℂ}
    (hG : ActsCommute M bundleSort [] T G)
    (hc : CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier []))
      ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T)) G) :
    (∀ η, pairHat bundleSort G * emptyIns (M := M) (sort := bundleSort4) (q := q) *
        listLeft (shoreFamily M) bundleSort4 η = adjLeft (shoreFamily M) bundleSort4 η *
          (pairHat bundleSort G * emptyIns (M := M) (sort := bundleSort4) (q := q))) ∧
    (∀ η, pairHat bundleSort G * emptyIns (M := M) (sort := bundleSort4) (q := q) *
        listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T) η *
        (pairHat bundleSort G * emptyIns (M := M) (sort := bundleSort4) (q := q))) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hA := pairHat_actsCommute hM hG hc
  refine ⟨fun η => ?_, fun η => ?_⟩
  · rw [Matrix.mul_assoc, emptyIns_listLeft, ← Matrix.mul_assoc, (hA η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, show emptyIns (M := M) (sort := bundleSort4) (q := q) * listRight (shoreFamily M) bundleSort4 η =
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier []) η *
          emptyIns (M := M) (sort := bundleSort4) (q := q) from
        nilIns_listRight (K := shoreKindCharts M) (sort := bundleSort4) η,
      ← Matrix.mul_assoc, (hA η).2, Matrix.mul_assoc]

/-- **A padded anchor is not zero when the anchor is not.** -/
theorem padAnchor_ne_zero {T : List Bool}
    {G : Matrix ((shoreFamily M).Tup bundleSort × strType q T) ((shoreFamily M).Tup bundleSort × strType q []) ℂ}
    (hG : G * emptyIns (M := M) (sort := bundleSort) (q := q) ≠ 0) :
    pairHat bundleSort G * emptyIns (M := M) (sort := bundleSort4) (q := q) ≠ 0 := by
  intro h0
  apply hG
  ext ⟨o, t⟩ η
  obtain ⟨z⟩ : Nonempty ((shoreFamily M).Tup bundleSort) := ⟨η⟩
  have e := congrFun (congrFun h0 ((shoreFamily M).tupJoin bundleSort bundleSort z o, t))
    ((shoreFamily M).tupJoin bundleSort bundleSort z η)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, pairHat, emptyIns, Matrix.of_apply,
    (shoreFamily M).tupSplit_tupJoin, Matrix.zero_apply] at e ⊢
  rw [(shoreFamily M).sum_tupJoin bundleSort bundleSort] at e
  simp only [(shoreFamily M).tupSplit_tupJoin, (shoreFamily M).tupJoin_eq_iff, Fintype.sum_unique] at e
  simp only [ite_and] at e
  simp [Finset.sum_ite_eq'] at e
  simpa [Fintype.sum_unique, Finset.sum_ite_eq'] using e

end SymPlGH.Paper.Section15Steps
