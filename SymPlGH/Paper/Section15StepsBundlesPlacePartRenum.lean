module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartFree
public import SymPlGH.Paper.Section15StepsBundlesBraidPlace

/-!
# Section 15.11, Lemma 15.59 at any place: the part of the bundle at a place is the lift at that place, as a bimodule

For a list algebra `𝒩` and a place `c = (𝔩, 𝔯)`, a realisable renumbering `β : 𝒪 ⊗ ℛ → 𝒩` carrying the numbers of `𝒪`
to `𝔩` and `𝔯` (`placeBraid_exists`) carries the identification at the place of `𝒪` (`frontPart_bimodule`) to `c`:
`W_c = (β ⊗ 1) W` is an isometry from the lift `X^♮_c` (the lift over `𝒪 ⊗ ℛ` renumbered by `β`) onto the part
`Θ_c(𝒩 ⊗ X̲)`, and it carries the two actions of `𝒩` on the lift to those on `𝒩 ⊗ X̲` (Lemma 15.59).

* `renumPart_iso`, `renumPart_left`, `renumPart_right`: a bimodule identification renumbered;
* `renum_bundleTheta`: `(β ⊗ 1) Θ (β ⊗ 1)^* = Θ_c`;
* `placeLift`, `placeW`, `bundlePart_place_bimodule`: **Lemma 15.59, the bimodule**, at a place with further numbers.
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

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β) {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
  (W : Matrix (F.Tup sA × L) L' ℂ)

include hβ in
/-- A renumbered isometry is an isometry. -/
theorem renumPart_iso (hW : Wᴴ * W = 1) : (renumW β L * W)ᴴ * (renumW β L * W) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (renumW β L)ᴴ, renumW_iso hβ, Matrix.one_mul, hW]

include hβ in
/-- **A renumbered identification carries the left actions**, the renumbered lift acting through `β^*`. -/
theorem renumPart_left (lY : (F.Tup sA → ℂ) → Matrix L' L' ℂ)
    (hW : ∀ η, W * lY η = adjLeft (Y := L) F sA η * W) (η : F.Tup sB → ℂ) :
    renumW β L * W * lY (βᴴ *ᵥ η) = adjLeft (Y := L) F sB η * (renumW β L * W) := by
  have h := renumW_adjLeft hβ (Y := L) (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at h
  rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

include hβ in
/-- **A renumbered identification carries the right actions**, for a carrier passed naturally by `β`. -/
theorem renumPart_right (P : F.Carrier L) (hP : RenumPasses β P) (rY : (F.Tup sA → ℂ) → Matrix L' L' ℂ)
    (hW : ∀ η, W * rY η = adjRight F sA P η * W) (η : F.Tup sB → ℂ) :
    renumW β L * W * rY (βᴴ *ᵥ η) = adjRight F sB P η * (renumW β L * W) := by
  have h := renumW_adjRight hβ P hP (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at h
  rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

include hβ in
/-- The range of a renumbered isometry. -/
theorem renumPart_range (Θ : Matrix (F.Tup sA × L) (F.Tup sA × L) ℂ) (hW : W * Wᴴ = Θ) :
    (renumW β L * W) * (renumW β L * W)ᴴ = renumW β L * Θ * (renumW β L)ᴴ := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW, ← Matrix.mul_assoc]

/-- A list renumbering passes every carrier naturally. -/
theorem renumPasses_of_natural (hn : ListPassNatural β) (P : F.Carrier L) : RenumPasses β P :=
  ListPassNatural.framePassage P (hn P)

end Generic

section Theta

open SymPlGH.Evaluation.Odd.Codes (slotPoint)

variable {F : CodeFamily Bool} {Pt : ℕ} (sort : Fin (Pt + 2) → Bool) (t : Fin Pt → Bool)
  {β : Matrix (F.Tup sort) (F.Tup (CodeFamily.appendSort t bundleSort)) ℂ} (hβ : ListIso β)
  {L : Type} [Fintype L] [DecidableEq L] (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
  (l r : Fin (Pt + 2)) (hl : sort l = false) (hr : sort r = true)

include hβ in
/-- **The renumbering carries the part at the place of `𝒪` to the part at `c`**: if `β` carries the labels at the two
numbers of `𝒪` to those at `𝔩` and `𝔯`, then `(β ⊗ 1) Θ (β ⊗ 1)^* = Θ_c`. -/
theorem renum_bundleTheta
    (hsl : ∀ (a : F.X false) (a' : F.X (sort l)), HEq a a' →
      β *ᵥ F.appendedConst t bundleSort (slotPoint F bundleSort 0 a) = slotPoint F sort l a')
    (hsr : ∀ (b : F.X true) (b' : F.X (sort r)), HEq b b' →
      β *ᵥ F.appendedConst t bundleSort (slotPoint F bundleSort 1 b) = slotPoint F sort r b') :
    renumW β L * bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := Pt) (0 : Fin 2))
        (longPos (P := Pt) (1 : Fin 2)) (frontSort_zero t) (frontSort_one t) Bm * (renumW β L)ᴴ =
      bundleTheta sort l r hl hr Bm := by
  rw [bundleTheta_front_eq, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ q : F.Tup bundleSort, renumW β L * (listRight F (CodeFamily.appendSort t bundleSort)
      (F.appendedConst t bundleSort (Pi.single q 1)) ⊗ₖ Bm.l (Pi.single q 1)) * (renumW β L)ᴴ =
      listRight F sort (β *ᵥ F.appendedConst t bundleSort (Pi.single q 1)) ⊗ₖ Bm.l (Pi.single q 1) := by
    intro q
    rw [renumW, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, listRight_listIso hβ, Matrix.mul_assoc, hβ.coiso, Matrix.mul_one]
  simp only [hterm]
  rw [← sum_bundleMk]
  unfold bundleTheta
  refine (Fintype.sum_equiv (Equiv.cast (congrArg F.X hl)) _ _ fun a => ?_).symm
  refine (Fintype.sum_equiv (Equiv.cast (congrArg F.X hr)) _ _ fun b => ?_)
  rw [← bundlePoint_single]
  congr 2
  rw [bundlePoint, ← frameProd_appendedConst, brd_listIso_frameProd hβ]
  simp only [Equiv.cast_apply]
  erw [hsl _ a (cast_heq _ _), hsr _ b (cast_heq _ _)]
  rfl

end Theta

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

/-- **The lift of the object at the place `c` of `𝒩`**: the lift over `𝒪 ⊗ ℛ` at the place of `𝒪`, renumbered by `β`. -/
noncomputable abbrev placeLift :=
  SymPlGH.Paper.Section15Steps.PlaceLift.renumber hβ
    (fun T => ListPassNatural.strPassage hn (shoreKindCharts M) T)
    (fun T => Corner.GradeZeroRange.pass_renumber M xfer roots conj keep positive d hβ hn
      (isPlace_appended M bundleSort rest hpc) hpB rfl hreal hrealH
      (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := (k + 1) + (0 + 1)) M xfer roots conj keep
        positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc) (padded T))) T)
    (frontLift M xfer roots conj keep positive d B rest)

/-- The lift at `c` as a bimodule over `𝒩`, on `X̲ ⊗ ℛ`. -/
noncomputable abbrev placeBim : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort)
    (B.L × (shoreFamily M).Tup rest) :=
  (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).Λ.bim

/-- **The identification `W_c = (β ⊗ 1) W` of the lift at `c` with the part of the bundle at `c`.** -/
noncomputable abbrev placeW : Matrix ((shoreFamily M).Tup sort × B.L) (B.L × (shoreFamily M).Tup rest) ℂ :=
  renumW β B.L * partW M xfer roots conj keep positive d B rest

/-- **Lemma 15.59, the bimodule**: for a place `c = (𝔩, 𝔯)` of `𝒩` and a renumbering `β : 𝒪 ⊗ ℛ → 𝒩` carrying the
labels at the numbers of `𝒪` to those at `𝔩` and `𝔯`, the part `Θ_c(𝒩 ⊗ X̲)` of the bundle on which its labels are
the entries of the list at `c` is the lift `X^♮_c`, as a bimodule: `W_c` is an isometry with range `Θ_c`, carrying the
left and right actions of `𝒩` on the lift to those on `𝒩 ⊗ X̲`. -/
theorem bundlePart_place_bimodule (l r : Fin (k + 1 + 2)) (hl : sort l = false) (hr : sort r = true)
    (hsl : ∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
        slotPoint (shoreFamily M) sort l a')
    (hsr : ∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
        slotPoint (shoreFamily M) sort r b') :
    (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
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
          placeW M xfer roots conj keep positive d B sort rest (β := β)) := by
  obtain ⟨h1, h2, h3, h4⟩ := frontPart_bimodule M xfer roots conj keep positive d B rest
  refine ⟨renumPart_iso hβ _ h1, ?_, fun η => renumPart_left hβ _ _ h3 η,
    fun η => renumPart_right hβ _ _ (renumPasses_of_natural hn _) _ h4 η⟩
  rw [placeW, renumPart_range hβ _ _ h2]
  exact renum_bundleTheta sort rest hβ _ l r hl hr hsl hsr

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

/-- **`𝒪` has one place.** -/
theorem isPlace_bundle_unique {p p' : (shoreFamily M).Tup bundleSort → ℂ} (hp : IsPlace M bundleSort p)
    (hp' : IsPlace M bundleSort p') : p = p' := by
  obtain ⟨l, r, hl0, hr0, a, b, ha, hb, rfl⟩ := hp
  obtain ⟨l', r', hl0', hr0', a', b', ha', hb', rfl⟩ := hp'
  have e : ∀ i : Fin 2, bundleSort i = false → i = 0 := by decide
  have e' : ∀ i : Fin 2, bundleSort i = true → i = 1 := by decide
  obtain rfl := e l hl0
  obtain rfl := e l' hl0'
  obtain rfl := e' r hr0
  obtain rfl := e' r' hr0'
  rw [eq_of_heq (ha.trans ha'.symm), eq_of_heq (hb.trans hb'.symm)]

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.59, the bimodule, at every place of a list algebra with further numbers**: for a place `c` of `𝒩`
there are numbers `𝔩, 𝔯` of `c`, a renumbering `β` and the lift `X^♮_c` at `c` (`placeLift`) such that `W_c` is an
isometry onto the part `Θ_c(𝒩 ⊗ X̲)` of the bundle, carrying the two actions of `𝒩` on the lift to those on `𝒩 ⊗ X̲`. -/
theorem bundlePart_bimodule {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {pN : (shoreFamily M).Tup sort → ℂ}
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
      (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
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
            placeW M xfer roots conj keep positive d B sort rest (β := β)) := by
  obtain ⟨l, r, hl0, hr0, rest, β, p0, hp0, -, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_exists M xfer conj keep positive sort hpN
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  exact ⟨l, r, hl0, hr0, rest, β, hβ, hn, hreal, hrealH, hpB, hplace,
    bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB l r hl0 hr0 hsl hsr⟩

end Exists

end SymPlGH.Paper.Section15Steps
