module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartPassRenum
public import SymPlGH.Paper.Section15StepsBundlesPlacePartRenum

/-!
# Section 15.11, Lemma 15.59 at any place: the passages through the strings

For a place `c` of a list algebra `𝒩` with further numbers and the renumbering `β : 𝒪 ⊗ ℛ → 𝒩` of the place, the
identification `W_c = (β ⊗ 1) W` of the lift `X^♮_c` at `c` with the part `Θ_c(𝒩 ⊗ X̲)` of the bundle carries the
passage of the lift through a string `T`, read on the free modules, to the passage
`Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of the bundle: on the part at `c`, `R̲_{X,T}` is `R^c` (Lemma 15.59).

* `placePass`, `placePart_pass`: the passage of the lift at `c`, and the passage clause at the place `c`;
* `bundlePart_pass`: the bimodule and the passages, at every place of a list algebra with further numbers.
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
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **The passage of the lift at the place `c` through a string**, on `X̲ ⊗ ℛ`. -/
noncomputable abbrev placePass (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × (B.L × (shoreFamily M).Tup rest))
      ((B.L × (shoreFamily M).Tup rest) × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).R T

/-- **Lemma 15.59, the passages through the strings, at a place `c`**: `W_c` carries the passage of the lift `X^♮_c`
through a string `T`, read on the free modules over `𝒩`, to the passage `Ξ_T` of `𝒩 ⊗ X̲`:
`(1_T ⊗ W_c) R̲^c = Ξ_T (W_c ⊗ 1_T)`. -/
theorem placePart_pass (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B sort rest (β := β)) *
        ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
            (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
          placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
          freeRA sort (strType q T) (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
      bundleListPass sort ((shoreKindCharts M).strCarrier T)
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
        (placeW M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  have h := freeRead_renumber hβ ((shoreKindCharts M).strCarrier T) (renumPasses_of_natural hn _)
    (frontBim M xfer roots conj keep positive d B rest) (frontPass M xfer roots conj keep positive d B rest T)
  exact (congrArg (fun Z => ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
      placeW M xfer roots conj keep positive d B sort rest (β := β)) * Z) h).trans
    (renumPart_pass _ (renumPasses_of_natural hn _) _ _ _ (frontPart_pass M xfer roots conj keep positive d B rest T))

end Bundle

section Exists

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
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

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.59, the bimodule and the passages through the strings, at every place of a list algebra with further
numbers**: for a place `c` of `𝒩` there are numbers `𝔩, 𝔯` of `c`, a renumbering `β` and the lift `X^♮_c` at `c` such
that `W_c` is an isometry onto the part `Θ_c(𝒩 ⊗ X̲)`, carrying the two actions of `𝒩` on the lift to those on
`𝒩 ⊗ X̲` and the passage of the lift through every string `T`, read on the free modules, to the passage
`Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of the bundle. -/
theorem bundlePart_pass {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
      ∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeW M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeW M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr,
    fun T => placePart_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T⟩

end Exists

end SymPlGH.Paper.Section15Steps
