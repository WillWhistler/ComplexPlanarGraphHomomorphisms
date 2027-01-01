module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartMaps
public import SymPlGH.Paper.Section15StepsBundlesPlacePartRenum
public import SymPlGH.Paper.Section15StepsBundlesPairNatural

/-!
# Section 15.11, Lemma 15.59 at any place: on the parts of the bundles at `c`, the lifted maps are `f̲`

For a map `f : X → X₁` of `𝔉₀` between two bundles, with its lift `f̲` over `𝒪`, and a place `c` of a list algebra
`𝒩` with further numbers, the renumbering `β : 𝒪 ⊗ ℛ → 𝒩` carries the lift `f̲ ⊗ 1` of `f` at the place of `𝒪`
(`frontLift_isLiftOf`) to a lift of `f` between the lifts `X^♮_c` and `X₁^♮_c` at `c`, and `W_c = (β ⊗ 1) W` carries it to
`1 ⊗ f̲` on the parts of the bundles: `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)` (Lemma 15.59).

* `placeLift_isLiftOf`, `placeW_natural`: at a place with a given renumbering;
* `bundlePart_maps`: **Lemma 15.59, the bimodules and the lifted maps**, at every place with further numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B₁.X f) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl)

section Place

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

variable {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

include hf hfl in
/-- **Lemma 15.56(d) at a place `c`**: the lift of `f` between the lifts `X^♮_c` and `X₁^♮_c` at `c` is `f̲ ⊗ 1`. -/
theorem placeLift_isLiftOf :
    IsLiftOf (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
      (placeLift M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) :=
  isLiftOf_renumber hβ _ _ _ _ _ (frontLift_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl rest)

include hf hfl in
/-- **Lemma 15.59, the lifted maps, at a place `c`**: the identifications `W_c` of the lifts at `c` with the parts
`Θ_c(𝒩 ⊗ X̲)` and `Θ_c(𝒩 ⊗ X̲₁)` of the bundles carry the lift `f̲ ⊗ 1` of `f` to `1 ⊗ f̲`. -/
theorem placeW_natural :
    placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) *
        placeW M xfer roots conj keep positive d B sort rest (β := β) := by
  have h := partW_natural M xfer roots conj keep positive d B B₁ hf fl hfl rest
  have hc := kron_one_comm_one_kron_rect β fl
  unfold placeW renumW
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

end Place

section Exists

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

include hf hfl in
/-- **Lemma 15.59, the bimodules and the lifted maps, at every place of a list algebra with further numbers**: for a
place `c` of `𝒩` there are numbers `𝔩, 𝔯` of `c` and a renumbering `β` such that, for both bundles, `W_c` is an
isometry from the lift at `c` onto the part `Θ_c(𝒩 ⊗ X̲)` carrying the two actions of `𝒩`, the lift of `f` between
the lifts at `c` is `f̲ ⊗ 1`, and `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. -/
theorem bundlePart_maps {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
    (hpN : IsPlace M sort pN) :
    ∃ (l r : Fin (k + 1 + 2)) (hl : sort l = false) (hr : sort r = true) (rest : Fin (k + 1) → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)),
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc = pN ∧
      ((placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
          placeW M xfer roots conj keep positive d B sort rest (β := β) = 1 ∧
        placeW M xfer roots conj keep positive d B sort rest (β := β) *
            (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B) ∧
        (∀ η, placeW M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B.L) (shoreFamily M) sort η * placeW M xfer roots conj keep positive d B sort rest (β := β)) ∧
        (∀ η, placeW M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
            placeW M xfer roots conj keep positive d B sort rest (β := β))) ∧
      ((placeW M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ *
          placeW M xfer roots conj keep positive d B₁ sort rest (β := β) = 1 ∧
        placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeW M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B₁) ∧
        (∀ η, placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B₁.L) (shoreFamily M) sort η * placeW M xfer roots conj keep positive d B₁ sort rest (β := β)) ∧
        (∀ η, placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B₁) η *
            placeW M xfer roots conj keep positive d B₁ sort rest (β := β))) ∧
      IsLiftOf (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
        (placeLift M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) ∧
      placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
          (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
        ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) *
          placeW M xfer roots conj keep positive d B sort rest (β := β) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    bundlePart_place_bimodule M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    placeLift_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeW_natural M xfer roots conj keep positive d B B₁ hf fl hfl sort rest (β := β)⟩

end Exists

end Bundle

end SymPlGH.Paper.Section15Steps
