module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartPassPlace
public import SymPlGH.Paper.Section15StepsBundlesPlacePartMapsPlace
public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortestPassPlace
public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortestMaps
public import SymPlGH.Paper.Section15StepsBundlesPlacePartCross
public import SymPlGH.Paper.Section15StepsBundlesPlacePartCrossShort

/-!
# Section 15.11, Lemma 15.59: the part of a bundle at a place is the lift at that place

For a list algebra `𝒩` and a place `c`, the part `Θ_c(𝒩 ⊗ X̲)` of the bundle on which its labels are the entries of
the list at `c` is the lift `X^♮_c`, as a bimodule, with the passages through the strings, the lifted maps and the
passages of the lifts through one another (Lemma 15.59).

* `bundlePart_pass_maps`: at a place of a list algebra with further numbers, the bimodules, the passages through the
  strings of both bundles and the lifted maps, for one renumbering of the place;
* `bundlePart_pass_maps_short`: the same at the place of a list algebra with no further numbers;
* `bundlePart_lemma`: **Lemma 15.59** for a list algebra with further numbers, with the passages of the lifts
  through one another between two places;
* `bundlePart_lemma_short`: the same for a list algebra with no further numbers.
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

section Exists

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

include hf hfl in
/-- **Lemma 15.59 at every place of a list algebra with further numbers: the bimodules, the passages through the
strings and the lifted maps.** For a place `c` of `𝒩` there are numbers `𝔩, 𝔯` of `c` and a renumbering `β` of
`𝒪 ⊗ ℛ` onto `𝒩` such that, for both bundles `X̲` and `X̲₁`, `W_c` is an isometry from the lift `X^♮_c` onto the part
`Θ_c(𝒩 ⊗ X̲)`, carrying the two actions of `𝒩` and the passage of the lift through every string `T` (read on the free
modules) to the passage `Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of the bundle, the lift of `f` between the lifts at `c`
is `f̲ ⊗ 1`, and `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. -/
theorem bundlePart_pass_maps {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeW M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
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
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B₁ sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B₁.L) (B₁.L × strType q T) ℂ from bundlePass B₁.base T) *
            (placeW M xfer roots conj keep positive d B₁ sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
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
    fun T => placePart_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T,
    bundlePart_place_bimodule M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placePart_pass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T,
    placeLift_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeW_natural M xfer roots conj keep positive d B B₁ hf fl hfl sort rest (β := β)⟩

include hf hfl in
/-- **Lemma 15.59 at the place of a list algebra with no further numbers: the bimodules, the passages through the
strings and the lifted maps.** For a place `c` of `𝒩` there are numbers `𝔩, 𝔯` of `c` and a renumbering `β` of
`𝒪 ⊗ ℛ` onto `𝒩` such that, for both bundles `X̲` and `X̲₁`, `W_c` is an isometry from the lift `X^♮_c` onto the part
`Θ_c(𝒩 ⊗ X̲)`, carrying the two actions of `𝒩` and the passage of the lift through every string `T` (read on the free
modules) to the passage `Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of the bundle, the lift of `f` between the lifts at `c`
is `f̲ ⊗ 1`, and `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. -/
theorem bundlePart_pass_maps_short (sort : Fin (0 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
    (hpN : IsPlace M sort pN) :
    ∃ (l r : Fin (0 + 2)) (hl : sort l = false) (hr : sort r = true) (rest : Fin 0 → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)),
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc = pN ∧
      ((placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
          placeWShort M xfer roots conj keep positive d B sort rest (β := β) = 1 ∧
        placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
            placeWShort M xfer roots conj keep positive d B sort rest (β := β))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePassShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      ((placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ *
          placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) = 1 ∧
        placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B₁) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B₁.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B₁) η *
            placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePassShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B₁.L) (B₁.L × strType q T) ℂ from bundlePass B₁.base T) *
            (placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      IsLiftOf (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
        (placeLiftShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) ∧
      placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
          (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
        ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) *
          placeWShort M xfer roots conj keep positive d B sort rest (β := β) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placeWShort_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placeWShort_pass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T,
    placeLiftShort_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeWShort_natural M xfer roots conj keep positive d B B₁ fl hfl sort rest (β := β)⟩

end Exists

section Final

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

variable (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (lxfer : LocalToFine D period M.X hl hr)

include hf hfl lxfer in
/-- **Lemma 15.59, the part of a bundle at a place is the lift at that place**, for a list algebra `𝒩` with further
numbers. For places `c` and `c'` of `𝒩` there are renumberings `β`, `β'` onto `𝒩` carrying the numbers of `𝒪` to `c`
and to `c'` such that: the part `Θ_c(𝒩 ⊗ X̲)` is the lift `X^♮_c` through `W_c`, as a bimodule over `𝒩`, for the
bundles `X̲` and `X̲₁`, and `Θ_{c'}(𝒩 ⊗ Y̲)` is `Y^♮_{c'}` through `W_{c'}`; on these parts the passage `R̲_{X,T}`
through every string is the passage `R^c` of the lift, read on the free modules; the lift of a map `f` of `𝔉₀` is
`f̲ ⊗ 1` and `W_c` carries it to `1 ⊗ f̲`; and between the parts at `c` and at `c'` the passage `R̲_{X,Y}` of the
bundles is the passage `c_{X,Y}` of the lifts: `c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})`, where `K_{X,Y}` and
`K_{Y,X}` identify `(𝒩 ⊗ X̲) ⊗ Y̲` with `X^♮_c ⊗_𝒩 Y^♮_{c'}` and `(𝒩 ⊗ Y̲) ⊗ X̲` with `Y^♮_{c'} ⊗_𝒩 X^♮_c`. -/
theorem bundlePart_lemma {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {pN pN' : (shoreFamily M).Tup sort → ℂ}
    (hpN : IsPlace M sort pN) (hpN' : IsPlace M sort pN') :
    ∃ (l r : Fin (k + 1 + 2)) (hl : sort l = false) (hr : sort r = true)
      (rest : Fin (k + 1) → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))
      (l' r' : Fin (k + 1 + 2)) (hl' : sort l' = false) (hr' : sort r' = true)
      (rest' : Fin (k + 1) → Bool)
      (β' : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest' bundleSort)) ℂ)
      (hβ' : ListIso β') (hn' : ListPassNatural β')
      (hreal' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β')
      (hrealH' : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)) β'ᴴ)
      (hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc)),
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc = pN ∧
      β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc = pN' ∧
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
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeW M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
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
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B₁ sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B₁.L) (B₁.L × strType q T) ℂ from bundlePass B₁.base T) *
            (placeW M xfer roots conj keep positive d B₁ sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      IsLiftOf (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
        (placeLift M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) ∧
      placeW M xfer roots conj keep positive d B₁ sort rest (β := β) *
          (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
        ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) * placeW M xfer roots conj keep positive d B sort rest (β := β) ∧
      ((placeW M xfer roots conj keep positive d B' sort rest' (β := β'))ᴴ *
          placeW M xfer roots conj keep positive d B' sort rest' (β := β') = 1 ∧
        placeW M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))ᴴ =
          bundleTheta sort l' r' hl' hr' (partBim M xfer roots conj keep positive d B') ∧
        (∀ η, placeW M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l η =
          adjLeft (Y := B'.L) (shoreFamily M) sort η * placeW M xfer roots conj keep positive d B' sort rest' (β := β')) ∧
        (∀ η, placeW M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B') η *
            placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B' sort rest' (β := β')) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)ᴴ *
              placePass M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B'.L) (B'.L × strType q T) ℂ from bundlePass B'.base T) *
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β') ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      ((placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') *
          (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) =
        (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ =
        balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ =
        balanceWith sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) =
        (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') =
        oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') * ((placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))))) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  obtain ⟨l', r', hl0', hr0', rest', β', p0', hp0', -, hβ', hn', hreal', hrealH', hplace', hsl', hsr'⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN'
  rw [isPlace_bundle_unique M hp0 hpc] at hplace
  rw [isPlace_bundle_unique M hp0' hpc] at hplace'
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) := hplace ▸ hpN
  have hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc) := hplace' ▸ hpN'
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB,
    l', r', hl0', hr0', rest', β', hβ', hn', hreal', hrealH', hpB', hplace, hplace',
    bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placePart_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T,
    bundlePart_place_bimodule M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placePart_pass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T,
    placeLift_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeW_natural M xfer roots conj keep positive d B B₁ hf fl hfl sort rest (β := β),
    bundlePart_place_bimodule M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' l' r' hl0'
      hr0' hsl' hsr',
    fun T => placePart_pass M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' T,
    bundlePart_cross M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB
      rest' hβ' hn' hreal' hrealH' hpB'⟩

include hf hfl lxfer in
/-- **Lemma 15.59, the part of a bundle at a place is the lift at that place**, for a list algebra `𝒩` with no further
numbers. For places `c` and `c'` of `𝒩` there are renumberings `β`, `β'` onto `𝒩` carrying the numbers of `𝒪` to `c`
and to `c'` such that: the part `Θ_c(𝒩 ⊗ X̲)` is the lift `X^♮_c` through `W_c`, as a bimodule over `𝒩`, for the
bundles `X̲` and `X̲₁`, and `Θ_{c'}(𝒩 ⊗ Y̲)` is `Y^♮_{c'}` through `W_{c'}`; on these parts the passage `R̲_{X,T}`
through every string is the passage `R^c` of the lift, read on the free modules; the lift of a map `f` of `𝔉₀` is
`f̲ ⊗ 1` and `W_c` carries it to `1 ⊗ f̲`; and between the parts at `c` and at `c'` the passage `R̲_{X,Y}` of the
bundles is the passage `c_{X,Y}` of the lifts: `c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})`, where `K_{X,Y}` and
`K_{Y,X}` identify `(𝒩 ⊗ X̲) ⊗ Y̲` with `X^♮_c ⊗_𝒩 Y^♮_{c'}` and `(𝒩 ⊗ Y̲) ⊗ X̲` with `Y^♮_{c'} ⊗_𝒩 X^♮_c`. -/
theorem bundlePart_lemma_short (sort : Fin (0 + 2) → Bool) {pN pN' : (shoreFamily M).Tup sort → ℂ}
    (hpN : IsPlace M sort pN) (hpN' : IsPlace M sort pN') :
    ∃ (l r : Fin (0 + 2)) (hl : sort l = false) (hr : sort r = true)
      (rest : Fin 0 → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))
      (l' r' : Fin (0 + 2)) (hl' : sort l' = false) (hr' : sort r' = true)
      (rest' : Fin 0 → Bool)
      (β' : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest' bundleSort)) ℂ)
      (hβ' : ListIso β') (hn' : ListPassNatural β')
      (hreal' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β')
      (hrealH' : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)) β'ᴴ)
      (hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc)),
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc = pN ∧
      β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc = pN' ∧
      ((placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
          placeWShort M xfer roots conj keep positive d B sort rest (β := β) = 1 ∧
        placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
            placeWShort M xfer roots conj keep positive d B sort rest (β := β))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePassShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      ((placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ *
          placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) = 1 ∧
        placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B₁) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B₁.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B₁) η *
            placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePassShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B₁.L) (B₁.L × strType q T) ℂ from bundlePass B₁.base T) *
            (placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      IsLiftOf (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
        (placeLiftShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) ∧
      placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
          (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
        ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) * placeWShort M xfer roots conj keep positive d B sort rest (β := β) ∧
      ((placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))ᴴ *
          placeWShort M xfer roots conj keep positive d B' sort rest' (β := β') = 1 ∧
        placeWShort M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))ᴴ =
          bundleTheta sort l' r' hl' hr' (partBim M xfer roots conj keep positive d B') ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l η =
          adjLeft (Y := B'.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B' sort rest' (β := β') *
            (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B') η *
            placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) ∧
      (∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)ᴴ *
              placePassShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B'.L) (B'.L × strType q T) ℂ from bundlePass B'.base T) *
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β') ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ))) ∧
      ((placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') *
          (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) =
        (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ =
        balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ =
        balanceWith sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) =
        (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') =
        oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B') * ((placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))))) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  obtain ⟨l', r', hl0', hr0', rest', β', p0', hp0', -, hβ', hn', hreal', hrealH', hplace', hsl', hsr'⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN'
  rw [isPlace_bundle_unique M hp0 hpc] at hplace
  rw [isPlace_bundle_unique M hp0' hpc] at hplace'
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc) := hplace ▸ hpN
  have hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc) := hplace' ▸ hpN'
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB,
    l', r', hl0', hr0', rest', β', hβ', hn', hreal', hrealH', hpB', hplace, hplace',
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placeWShort_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placeWShort_pass M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB T,
    placeLiftShort_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeWShort_natural M xfer roots conj keep positive d B B₁ fl hfl sort rest (β := β),
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' l' r' hl0'
      hr0' hsl' hsr',
    fun T => placeWShort_pass M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB' T,
    bundlePart_cross_short M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB
      rest' hβ' hn' hreal' hrealH' hpB'⟩

end Final

end Bundle

end SymPlGH.Paper.Section15Steps
