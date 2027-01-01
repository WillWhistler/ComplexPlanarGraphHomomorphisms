module

public import SymPlGH.Paper.Section15StepsBundlesStringPass
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYB

/-!
# Section 15.11, Lemma 15.57: the passage of a bundle through a string of legs is natural for the maps of strings

For an object `X` with its lift `X^♮` at the place of `𝒪 = 𝒞_L ⊗ 𝒞_R` and the bundle `X̲`, the passage
`R̲_{X,T} = freeL^* R_{X,T} freeR` of the bundle through a string `T` of legs (Lemma 15.57) is natural for every map
`f : T → T'` of the strings that the coarse label wires pass (a map of the carriers of the coarse codes) and whose
padding `1 ⊗ f` on `𝒪 ⊗ T` the lift carries, `R_{X,T'} (1 ⊗ (1 ⊗ f)) = ((1 ⊗ f) ⊗ 1) R_{X,T}` (the anchor rule (L5),
or the rule (L4) at an idempotent):

  `R̲_{X,T'} (1 ⊗ f) = (f ⊗ 1) R̲_{X,T}`.

* `insH_string`, `insHR_adj_string`: the insertions `y ↦ e_g ⊗ y` and `y ↦ y ⊗ e_g` carry `f`;
* `freeR_string_natural`, `freeL_adj_string_natural`: the free identifications carry `1 ⊗ f`;
* `bundlePass_natural_of_anchor`: the naturality of `R̲_{X,T}` from the anchor rule of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Free

variable {F : CodeFamily Bool} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The insertion `y ↦ e_g ⊗ y` carries every map of the strings.** -/
theorem insH_string (g : F.Tup bundleSort) (f : Matrix Y' Y ℂ) :
    insH Y' g * f = ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ f) * insH Y g := by
  ext ⟨a, y'⟩ y
  simp only [Matrix.mul_apply, insH, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases ha : a = g
  · subst ha
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and]
  · simp [ha, ite_and]

/-- **The adjoint of the insertion `y ↦ y ⊗ e_g` carries every map of the strings.** -/
theorem insHR_adj_string (g : F.Tup bundleSort) (f : Matrix Y' Y ℂ) :
    (insHR Y' g)ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ)) = f * (insHR Y g)ᴴ := by
  ext y' ⟨y, a⟩
  simp only [Matrix.mul_apply, insHR, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases ha : a = g
  · subst ha
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and]
  · simp [ha, ite_and]

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **The identification `X̲ ⊗ T → X^♮ ⊗ (𝒪 ⊗ T)` carries every map of the strings.** -/
theorem freeR_string_natural (r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) (f : Matrix Y' Y ℂ) :
    freeR (F := F) Y' r * ((1 : Matrix L L ℂ) ⊗ₖ f) =
      ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ f)) * freeR (F := F) Y r := by
  rw [freeR, freeR, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, insH_string]

/-- **The identification `T ⊗ X̲ → (𝒪 ⊗ T) ⊗ X^♮`, read back, carries every map of carriers of the coarse codes.** -/
theorem freeL_adj_string_natural {P : F.Carrier Y} {P' : F.Carrier Y'} {f : Matrix Y' Y ℂ}
    (hf : CodeFamily.Carrier.Hom P P' f) (l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) :
    (freeL P' l)ᴴ * (((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix L L ℂ)) =
      (f ⊗ₖ (1 : Matrix L L ℂ)) * (freeL P l)ᴴ := by
  rw [freeL, freeL, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← framePassage_natural_of_hom hf bundleSort, ← Matrix.mul_assoc, insHR_adj_string,
    Matrix.mul_assoc]

end Free

section Pass

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **Lemma 15.57, the passage of a bundle through a string of legs is natural for the maps of the strings**: for a
map `f : T → T'` of the carriers of the coarse codes whose padding `1 ⊗ f` the lift carries (the anchor rule),
`R̲_{X,T'} (1 ⊗ f) = (f ⊗ 1) R̲_{X,T}`. -/
theorem bundlePass_natural_of_anchor (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    {T T' : List Bool} {f : Matrix (strType q T') (strType q T) ℂ}
    (hf : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T') f)
    (ha : anchorRule Y T T'
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort) (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) ⊗ₖ f)) :
    bundlePass Y T' * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * bundlePass Y T := by
  unfold bundlePass
  rw [Matrix.mul_assoc, freeR_string_natural, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y.R T'), ha,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, freeL_adj_string_natural hf]
  simp only [Matrix.mul_assoc]

end Pass

section Anchored

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **A map of strings of legs over the place of `𝒪` for the rules of the lifts** (Lemma 15.43, rules (L4) and
(L5)), with its anchor: a realisable idempotent of `𝒪 ⊗ T` commuting with the two actions (no anchor), or a realisable
map `𝒪 ⊗ T → 𝒪 ⊗ T'` commuting with the two actions with an anchor `g₀ : 𝒪 → 𝒪 ⊗ T` commuting with the two actions
and `f g₀ ≠ 0`. -/
inductive AnchoredStringMap : (T T' : List Bool) →
    Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T')
      (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ →
    Option (Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
      (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) → Prop
  | idem {T : List Bool}
      (E : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
        (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ) :
      (shoreKindCharts M).Realisable bundleSort T T E → E * E = E → ActsCommute M bundleSort T T E →
      AnchoredStringMap T T E none
  | anchored {T T' : List Bool}
      (f : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T')
        (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ)
      (g₀ : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
        (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ) :
      (shoreKindCharts M).Realisable bundleSort T T' f → ActsCommute M bundleSort T T' f →
      (∀ η, g₀ * listLeft (shoreFamily M) bundleSort η = adjLeft (shoreFamily M) bundleSort η * g₀) →
      (∀ η, g₀ * listRight (shoreFamily M) bundleSort η =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) η * g₀) →
      f * g₀ ≠ 0 → AnchoredStringMap T T' f (some g₀)

variable {M}

/-- **A lift carries the anchored maps of strings** (rules (L4) and (L5)): a lift with the projection rule and the
anchor rule that passes the anchor `g₀` and `f g₀` unchanged satisfies `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`. -/
theorem anchorRule_of_anchoredStringMap {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
    {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (h4 : rule_L4 Y) (h5 : rule_L5 Y)
    {T T' : List Bool}
    {f : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T')
      (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ}
    {o : Option (Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T)
      (CodeFamily.Tup (shoreFamily M) bundleSort) ℂ)}
    (hf : AnchoredStringMap M T T' f o)
    (hp : ∀ g₀, o = some g₀ → LiftPassesUnchanged Y T g₀ ∧ LiftPassesUnchanged Y T' (f * g₀)) :
    anchorRule Y T T' f := by
  cases hf with
  | idem E hr hi ha => exact h4 _ E hr hi ha
  | anchored f g₀ hr ha hgl hgr hne =>
    exact (h5 _ _ f g₀ hr ha hgl hgr hne (hp g₀ rfl).1 (hp g₀ rfl).2).1

end Anchored

end SymPlGH.Paper.Section15Steps
