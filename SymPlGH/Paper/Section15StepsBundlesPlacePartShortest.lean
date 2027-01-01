module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartRenum

/-!
# Section 15.11, Lemma 15.59 over the shortest lists: a place of a list algebra with no further numbers

A list algebra `𝒩` whose sort has length two has one number of each kind, and its place is the pair of them. The proof
of Lemma 15.59 writes `𝒩 = 𝒪 ⊗ ℛ` with `ℛ` the empty list: then the lift over `𝒪 ⊗ ℛ` lives on `X̲ ⊗ ℛ` with
`ℛ = ℂ`, the further lists act by scalars (the unit law of the passage `τ` of `ℛ` through the lift: `τ = 1`), and
`W = Γ^* (w ⊗ 1)` is `w : x ↦ ∑_q e_q ⊗ l(e_q) x` itself. The renumbering `β : 𝒪 ⊗ ℛ → 𝒩` of the place then carries
the identification to the place of `𝒩` (Lemma 15.59).

* `tailVec_nil`, `framePassage_nil_apply`, `passLeftAct_nil`, `tailAct_nil`: the empty further list;
* `shortLift`, `shortBim`, `shortW`, `shortW_apply`: the lift at the place of `𝒪 ⊗ ℛ`, `ℛ` empty, and `W = w`;
* `shortPart_bimodule`: the part `Θ` of the bundle at that place is the lift, as a bimodule;
* `placeLiftShort`, `placeBimShort`, `placeWShort`, `bundlePart_place_bimodule_short`, `bundlePart_bimodule_short`:
  **Lemma 15.59, the bimodule**, at the place of a list algebra with no further numbers.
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

variable {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) (t : Fin 0 → Bool)

theorem tup_nil_eq (z z' : F.Tup t) : z = z' := funext fun i => i.elim0

/-- The only list on no numbers. -/
def tupNil : F.Tup t := fun i => i.elim0

/-- **An element of the empty further list is a scalar**: `tailVec ρ = ρ(∅) 𝟙`. -/
theorem tailVec_nil (ρ : F.Tup t → ℂ) :
    tailVec F s t ρ = ρ (tupNil t) • F.frameUnit (CodeFamily.appendSort t s) := by
  funext z
  simp only [tailVec, Pi.smul_apply, CodeFamily.frameUnit, smul_eq_mul, mul_one]
  rw [tup_nil_eq t (F.tupSplit t s z).2 (tupNil t)]

/-- **The passage of the empty list through a carrier is the identity.** -/
theorem framePassage_nil_apply {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (y : Y) (a c : F.Tup t)
    (y' : Y) : F.framePassage P t (y, a) (c, y') = (1 : Matrix Y Y ℂ) y y' := by
  show cableBlocks (fun i => P.pass (t i)) a c y y' = _
  simp only [cableBlocks, List.ofFn_zero, List.prod_nil]

/-- **The empty further list acts by scalars through its passage**: `passLeftAct τ ρ = ρ(∅) 1` for `τ = 1`. -/
theorem passLeftAct_nil {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (ρ : F.Tup t → ℂ) :
    passLeftAct (F.frameMul t) (F.framePassage P t) ρ = ρ (tupNil t) • (1 : Matrix (Y × F.Tup t) (Y × F.Tup t) ℂ) := by
  have : Subsingleton (F.Tup t) := ⟨tup_nil_eq t⟩
  ext ⟨y, a⟩ ⟨y', c⟩
  simp only [passLeftAct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, CodeFamily.frameMul_zero,
    framePassage_nil_apply, one_mul]
  rw [Fintype.sum_subsingleton _ (tupNil t), Fintype.sum_subsingleton _ (tupNil t)]
  rw [tup_nil_eq t a c]
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  split_ifs <;> ring

/-- **The empty further list acts by scalars on any module over `𝒩 ⊗ ℛ`**, `ℛ` empty. -/
theorem tailAct_nil {W : Type} [Fintype W] [DecidableEq W]
    {l : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix W W ℂ}
    (hl : IsLeftActionOf (F := F) (CodeFamily.appendSort t s) l) (ρ : F.Tup t → ℂ) :
    l (tailVec F s t ρ) = ρ (tupNil t) • (1 : Matrix W W ℂ) := by
  rw [tailVec_nil, hl.expand, ← hl.unit, hl.expand (F.frameUnit _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

section Front

variable (t : Fin 0 → Bool)

/-- **The lift of the object over `𝒪 ⊗ ℛ`, `ℛ` empty, at the place of `𝒪`** (Lemma 15.56), on `X̲ ⊗ ℛ`. -/
abbrev shortLift :=
  longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii

/-- The lift over `𝒪 ⊗ ℛ`, `ℛ` empty, as a bimodule. -/
abbrev shortBim : BimoduleWire ((shoreFamily M).frameMul (CodeFamily.appendSort t bundleSort))
    ((shoreFamily M).frameUnit (CodeFamily.appendSort t bundleSort)) (B.L × (shoreFamily M).Tup t) :=
  (shortLift M xfer roots conj keep positive d B t).Λ.bim

/-- **`W` for the bundle, with no further numbers.** -/
abbrev shortW := frontW t (partBim M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B)

/-- **With no further numbers `W` is `w`**: `W(z, y; x) = w(z, y; x) = l(e_z)(y, x)`. -/
theorem shortW_apply (z : (shoreFamily M).Tup bundleSort) (zt : (shoreFamily M).Tup t) (y x : B.L)
    (r : (shoreFamily M).Tup t) :
    shortW M xfer roots conj keep positive d B t ((shoreFamily M).tupJoin t bundleSort z zt, y) (x, r) =
      baseW (partBim M xfer roots conj keep positive d B).l (z, y) x := by
  show frontW t (partBim M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B)
    ((shoreFamily M).tupJoin t bundleSort z zt, y) (x, r) = _
  rw [frontW_block, Matrix.mul_apply, Fintype.sum_prod_type, baseW_apply]
  simp only [Matrix.conjTranspose_apply, framePassage_nil_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  have : Subsingleton ((shoreFamily M).Tup t) := ⟨tup_nil_eq t⟩
  rw [Fintype.sum_subsingleton _ r]
  simp

/-- **Lemma 15.59 at the place of `𝒪 ⊗ ℛ`, `ℛ` empty, the bimodule**: `W = w` is an isometry from the lift onto the
part `Θ` of the bundle, carrying the left and right actions of `𝒪 ⊗ ℛ` on the lift to those on `(𝒪 ⊗ ℛ) ⊗ X̲`. -/
theorem shortPart_bimodule :
    (shortW M xfer roots conj keep positive d B t)ᴴ * shortW M xfer roots conj keep positive d B t = 1 ∧
      shortW M xfer roots conj keep positive d B t * (shortW M xfer roots conj keep positive d B t)ᴴ =
        bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := 0) (0 : Fin 2))
          (longPos (P := 0) (1 : Fin 2)) (frontSort_zero t) (frontSort_one t)
          (partBim M xfer roots conj keep positive d B) ∧
      (∀ η, shortW M xfer roots conj keep positive d B t * (shortBim M xfer roots conj keep positive d B t).l η =
        adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort t bundleSort) η *
          shortW M xfer roots conj keep positive d B t) ∧
      (∀ η, shortW M xfer roots conj keep positive d B t * (shortBim M xfer roots conj keep positive d B t).r η =
        adjRight (shoreFamily M) (CodeFamily.appendSort t bundleSort) (partCarrier M xfer roots conj keep positive d B) η *
          shortW M xfer roots conj keep positive d B t) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hrt, hlt, hla, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort t hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii
  refine ⟨frontW_iso hM t _ _, frontW_range hM t _ _ (bundleBaseW_hom M xfer roots conj keep positive d B),
    fun η => ?_, fun η => ?_⟩
  · refine frontW_left hM t _ _ (bundleBaseW_hom M xfer roots conj keep positive d B) _
      (shortBim M xfer roots conj keep positive d B t).isLeftActionOf hla (fun e => ?_) η
    rw [tailAct_nil bundleSort t (shortBim M xfer roots conj keep positive d B t).isLeftActionOf, passLeftAct_nil]
  · exact frontW_right t _ _ (bundleBaseW_right M xfer roots conj keep positive d B) _
      (shortBim M xfer roots conj keep positive d B t).isRightActionOf hra hrt η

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

/-- **The lift of the object at the place of a list algebra with no further numbers**: the lift over `𝒪 ⊗ ℛ`, `ℛ`
empty, renumbered by `β`. -/
noncomputable abbrev placeLiftShort :=
  SymPlGH.Paper.Section15Steps.PlaceLift.renumber hβ
    (fun T => ListPassNatural.strPassage hn (shoreKindCharts M) T)
    (fun T => Corner.GradeZeroRange.pass_renumber M xfer roots conj keep positive d hβ hn
      (isPlace_appended M bundleSort rest hpc) hpB rfl hreal hrealH
      (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := 0 + (0 + 1)) M xfer roots conj keep
        positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc) (padded T))) T)
    (shortLift M xfer roots conj keep positive d B rest)

/-- The lift at the place, as a bimodule over `𝒩`, on `X̲ ⊗ ℛ`. -/
noncomputable abbrev placeBimShort : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort)
    (B.L × (shoreFamily M).Tup rest) :=
  (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).Λ.bim

/-- **The identification `W_c = (β ⊗ 1) w` of the lift at the place with the part of the bundle.** -/
noncomputable abbrev placeWShort : Matrix ((shoreFamily M).Tup sort × B.L) (B.L × (shoreFamily M).Tup rest) ℂ :=
  renumW β B.L * shortW M xfer roots conj keep positive d B rest

/-- **Lemma 15.59, the bimodule, with no further numbers**: for the place `c = (𝔩, 𝔯)` of `𝒩` and a renumbering
`β : 𝒪 ⊗ ℛ → 𝒩` (`ℛ` empty) carrying the labels at the numbers of `𝒪` to those at `𝔩` and `𝔯`, `W_c` is an isometry
from the lift `X^♮_c` onto the part `Θ_c(𝒩 ⊗ X̲)` of the bundle, carrying the left and right actions of `𝒩` on the
lift to those on `𝒩 ⊗ X̲`. -/
theorem bundlePart_place_bimodule_short (l r : Fin (0 + 2)) (hl : sort l = false) (hr : sort r = true)
    (hsl : ∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
        slotPoint (shoreFamily M) sort l a')
    (hsr : ∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
        slotPoint (shoreFamily M) sort r b') :
    (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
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
          placeWShort M xfer roots conj keep positive d B sort rest (β := β)) := by
  obtain ⟨h1, h2, h3, h4⟩ := shortPart_bimodule M xfer roots conj keep positive d B rest
  refine ⟨renumPart_iso hβ _ h1, ?_, fun η => renumPart_left hβ _ _ h3 η,
    fun η => renumPart_right hβ _ _ (renumPasses_of_natural hn _) _ h4 η⟩
  rw [placeWShort, renumPart_range hβ _ _ h2]
  exact renum_bundleTheta sort rest hβ _ l r hl hr hsl hsr

end Place

section Exists

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

/-- **Lemma 15.59, the bimodule, at the place of a list algebra with no further numbers**: there are the numbers
`𝔩, 𝔯` of the place, a renumbering `β` and the lift `X^♮_c` at the place (`placeLiftShort`) such that `W_c` is an
isometry onto the part `Θ_c(𝒩 ⊗ X̲)` of the bundle, carrying the two actions of `𝒩` on the lift to those on
`𝒩 ⊗ X̲`. -/
theorem bundlePart_bimodule_short (sort : Fin (0 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
      (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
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
            placeWShort M xfer roots conj keep positive d B sort rest (β := β)) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0
      hsl hsr⟩

end Exists

end Bundle

end SymPlGH.Paper.Section15Steps
