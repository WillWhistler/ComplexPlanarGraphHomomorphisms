module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortest
public import SymPlGH.Paper.Section15StepsBundlesPlacePartMapsPlace

/-!
# Section 15.11, Lemma 15.59 over the shortest lists: the lifted maps

For a map `f : X → X₁` of `𝔉₀` between two bundles, with its lift `f̲` over `𝒪`, and the place of a list algebra `𝒩`
with no further numbers, the lift of `f` between the lifts at the place is `f̲ ⊗ 1` (Lemma 15.56(d), carried by the
renumbering), and `W_c = (β ⊗ 1) w` carries it to `1 ⊗ f̲`: `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. With no further
numbers the passage of `ℛ` is the identity, so this is the naturality `w₁ f̲ = (1 ⊗ f̲) w` of `w` (Lemma 15.59).

* `framePassage_nil_natural`: the passage of the empty list is natural for every map;
* `shortLift_isLiftOf`, `shortW_natural`: at the place of `𝒪 ⊗ ℛ`, `ℛ` empty;
* `placeLiftShort_isLiftOf`, `placeWShort_natural`, `bundlePart_maps_short`: **Lemma 15.59, the bimodules and the
  lifted maps**, at the place of a list algebra with no further numbers.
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

section Nil

variable {F : CodeFamily Bool} (t : Fin 0 → Bool) {L L₁ : Type} [Fintype L] [DecidableEq L] [Fintype L₁]
  [DecidableEq L₁]

/-- **The passage of the empty list is natural for every map**: `c₁ (1 ⊗ g) = (g ⊗ 1) c`. -/
theorem framePassage_nil_natural (P : F.Carrier L) (P₁ : F.Carrier L₁) (g : Matrix L₁ L ℂ) :
    F.framePassage P₁ t * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ g) =
      (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage P t := by
  ext ⟨y, a⟩ ⟨c, x⟩
  obtain rfl := tup_nil_eq t c a
  have : Subsingleton (F.Tup t) := ⟨tup_nil_eq t⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, framePassage_nil_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_subsingleton _ c, if_true]
  simp [Finset.sum_ite_eq, ite_mul, mul_ite]

end Nil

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

section Front

variable (t : Fin 0 → Bool)

include hf hfl in
/-- **Lemma 15.56(d) for the bundles, with no further numbers**: the lift of `f` between the lifts over `𝒪 ⊗ ℛ`,
`ℛ` empty, is `f̲ ⊗ 1`. -/
theorem shortLift_isLiftOf :
    IsLiftOf (shortLift M xfer roots conj keep positive d B t) (shortLift M xfer roots conj keep positive d B₁ t) f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hd := longer_maps M xfer roots conj keep positive d bundleSort t hpc B.X B₁.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X)
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B₁.X) B.i B.hi B.hii
    B₁.i B₁.hi B₁.hii f (Corner.F0Map.to_longer M xfer roots conj keep positive d t hpc hf)
  have he : fl = B₁.iᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B.i :=
    isLiftOf_unique hpc hfl hd.1
  rw [he]
  exact hd.2

include hfl in
/-- **Lemma 15.59 at the place of `𝒪 ⊗ ℛ`, `ℛ` empty, the lifted maps**: `W₁ (f̲ ⊗ 1) = (1 ⊗ f̲) W`; with the passage
of the empty list the identity, this is the naturality of `w` (`baseW_natural`). -/
theorem shortW_natural :
    shortW M xfer roots conj keep positive d B₁ t * (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort))
        ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort)) ℂ) ⊗ₖ fl) *
        shortW M xfer roots conj keep positive d B t :=
  frontW_natural t (partBim M xfer roots conj keep positive d B) (partBim M xfer roots conj keep positive d B₁)
    (partCarrier M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B₁) fl
    (fun e => (hfl.1 e).1) (framePassage_nil_natural t _ _ fl)

include hfl in
/-- The naturality of `w` for the lift of a map, on the bundles (`baseW_natural`). -/
theorem bundleBaseW_natural :
    baseW (partBim M xfer roots conj keep positive d B₁).l * fl =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ fl) *
        baseW (partBim M xfer roots conj keep positive d B).l :=
  baseW_natural (partBim M xfer roots conj keep positive d B).l (partBim M xfer roots conj keep positive d B₁).l fl
    (fun e => (hfl.1 e).1)

end Front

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

include hf hfl in
/-- **Lemma 15.56(d) at the place of a list algebra with no further numbers**: the lift of `f` between the lifts at
the place is `f̲ ⊗ 1`. -/
theorem placeLiftShort_isLiftOf :
    IsLiftOf (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
      (placeLiftShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB) f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) :=
  isLiftOf_renumber hβ _ _ _ _ _ (shortLift_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl rest)

include hfl in
/-- **Lemma 15.59, the lifted maps, at the place of a list algebra with no further numbers**:
`W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. -/
theorem placeWShort_natural :
    placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
        (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fl) *
        placeWShort M xfer roots conj keep positive d B sort rest (β := β) := by
  have h := shortW_natural M xfer roots conj keep positive d B B₁ fl hfl rest
  have hc := kron_one_comm_one_kron_rect β fl
  unfold placeWShort renumW
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

end Place

section Exists

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

include hf hfl in
/-- **Lemma 15.59, the bimodules and the lifted maps, at the place of a list algebra with no further numbers**:
there are the numbers `𝔩, 𝔯` of the place and a renumbering `β` such that, for both bundles, `W_c` is an isometry
from the lift at the place onto the part `Θ_c(𝒩 ⊗ X̲)` carrying the two actions of `𝒩`, the lift of `f` between the
lifts at the place is `f̲ ⊗ 1`, and `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`. -/
theorem bundlePart_maps_short (sort : Fin (0 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
      ((placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ *
          placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) = 1 ∧
        placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))ᴴ =
          bundleTheta sort l r hl hr (partBim M xfer roots conj keep positive d B₁) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).l η =
          adjLeft (Y := B₁.L) (shoreFamily M) sort η *
            placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β)) ∧
        (∀ η, placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β) *
            (placeBimShort M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB).r η =
          adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B₁) η *
            placeWShort M xfer roots conj keep positive d B₁ sort rest (β := β))) ∧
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
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0
      hsl hsr,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B₁ sort rest hβ hn hreal hrealH hpB l r hl0 hr0
      hsl hsr,
    placeLiftShort_isLiftOf M xfer roots conj keep positive d B B₁ hf fl hfl sort rest hβ hn hreal hrealH hpB,
    placeWShort_natural M xfer roots conj keep positive d B B₁ fl hfl sort rest (β := β)⟩

end Exists

end Bundle

end SymPlGH.Paper.Section15Steps
