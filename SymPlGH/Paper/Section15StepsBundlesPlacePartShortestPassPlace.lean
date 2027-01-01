module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortestPass
public import SymPlGH.Paper.Section15StepsBundlesPlacePartPassRenum

/-!
# Section 15.11, Lemma 15.59 over the shortest lists: the passage clause

At the place of a list algebra `𝒩` with no further numbers the identification `W_c = (β ⊗ 1) w` of the lift `X^♮_c`
with the part `Θ_c(𝒩 ⊗ X̲)` of the bundle carries the passage of the lift through a string `T`, read on the free
modules, to the passage `Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of `𝒩 ⊗ X̲` (Lemma 15.59):

  `(1_T ⊗ W_c) R̲_c = Ξ_T (W_c ⊗ 1_T)`.

* `shortPart_pass`: at the place of `𝒪 ⊗ ℛ`, `ℛ` empty;
* `placeWShort_pass`: at the place of `𝒩`, through the renumbering;
* `bundlePart_pass_short`: **Lemma 15.59, the bimodule and the passages**, at the place of a list algebra with no
  further numbers.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.59 at the place of `𝒪 ⊗ ℛ`, `ℛ` empty, the passages**: `(1_T ⊗ W) R̲' = Ξ_T (W ⊗ 1_T)`. -/
theorem shortPart_pass (t : Fin 0 → Bool) (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ shortW M xfer roots conj keep positive d B t) *
        ((freeLA (CodeFamily.appendSort t bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
            (shortBim M xfer roots conj keep positive d B t).l)ᴴ * shortPass M xfer roots conj keep positive d B t T *
          freeRA (CodeFamily.appendSort t bundleSort) (strType q T) (shortBim M xfer roots conj keep positive d B t).r) =
      bundleListPass (CodeFamily.appendSort t bundleSort) ((shoreKindCharts M).strCarrier T)
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
        (shortW M xfer roots conj keep positive d B t ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
  frontW_pass_gen t (partBim M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B)
    ((shoreKindCharts M).strCarrier T) _ (bundlePass_hom M xfer roots conj keep positive d B T)
    (fun q => basePass_left (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T)
      B.base.Λ.bim.isLeftActionOf B.base.Λ.bim.isRightActionOf (B.base.R T) (B.base.isPass T).1
      (B.base.isPass T).2.1 (B.base.isPass T).2.2.1 q)
    _ (shortLift_pass_free M xfer roots conj keep positive d B t T)

section Place

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

variable (sort : Fin (0 + 2) → Bool) (rest : Fin 0 → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **The passage of the lift at the place through a string**, on `X̲ ⊗ ℛ`. -/
noncomputable abbrev placePassShort (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × (B.L × (shoreFamily M).Tup rest))
      ((B.L × (shoreFamily M).Tup rest) × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).R T

/-- **Lemma 15.59, the passages, at the place of a list algebra with no further numbers**: the identification `W_c`
carries the passage of the lift `X^♮_c` through `T`, read on the free modules, to `Ξ_T`:
`(1_T ⊗ W_c) R̲_c = Ξ_T (W_c ⊗ 1_T)`. -/
theorem placeWShort_pass (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
        ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
          placePassShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
          freeRA sort (strType q T) (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
      bundleListPass sort ((shoreKindCharts M).strCarrier T)
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
        (placeWShort M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  have hQ := ListPassNatural.strPassage hn (shoreKindCharts M) T
  have hfr := freeRead_renumber hβ ((shoreKindCharts M).strCarrier T) hQ
    (shortBim M xfer roots conj keep positive d B rest) (shortPass M xfer roots conj keep positive d B rest T)
  have h := shortPart_pass M xfer roots conj keep positive d B rest T
  calc _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (renumW β B.L * shortW M xfer roots conj keep positive d B rest)) *
        ((freeLA (CodeFamily.appendSort rest bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
            (shortBim M xfer roots conj keep positive d B rest).l)ᴴ *
          shortPass M xfer roots conj keep positive d B rest T *
          freeRA (CodeFamily.appendSort rest bundleSort) (strType q T)
            (shortBim M xfer roots conj keep positive d B rest).r) := by
        rw [← hfr]; rfl
    _ = _ := renumPart_pass ((shoreKindCharts M).strCarrier T) hQ _ _ _ h

end Place

section Exists

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

/-- **Lemma 15.59, the bimodule and the passages, at the place of a list algebra with no further numbers**: there
are the numbers `𝔩, 𝔯` of the place and a renumbering `β` such that `W_c` is an isometry from the lift `X^♮_c` onto
the part `Θ_c(𝒩 ⊗ X̲)` of the bundle, carrying the two actions of `𝒩` on the lift to those on `𝒩 ⊗ X̲`, and carrying
the passage of the lift through every string `T`, read on the free modules, to `Ξ_T`. -/
theorem bundlePart_pass_short (sort : Fin (0 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
          adjLeft (Y := B.L) (shoreFamily M) sort η *
            placeWShort M xfer roots conj keep positive d B sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
            placeWShort M xfer roots conj keep positive d B sort rest (β := β))) ∧
      ∀ T : List Bool,
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
            placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
            ((freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l)ᴴ *
              placePassShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
              freeRA sort (strType q T)
                (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r) =
          bundleListPass sort ((shoreKindCharts M).strCarrier T)
              (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) *
            (placeWShort M xfer roots conj keep positive d B sort rest (β := β) ⊗ₖ
              (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0
      hsl hsr,
    fun T => placeWShort_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T⟩

end Exists

end Bundle

end SymPlGH.Paper.Section15Steps
