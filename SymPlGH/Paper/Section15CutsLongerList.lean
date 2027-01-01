module

public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15CutsLiftIntertwiner

/-!
# Lemma 15.72(iii): the bundles realised on a longer list, and the passage of a lift through them

Paragraph *The projection rule with the larger numbering* of Lemma 15.67: by (10b) and (11b) the realisations carry
the lists of the bundles, isometrically up to a positive factor, onto the range of a realisable projection `π` on a
string of legs over a longer list algebra of the coarse classes; by (L4) over that algebra the passage of the lift of an
object of grade zero commutes with `π`, and compressed by the realisations it is the passage of the lift through the
bundles (15.liftcross).

* `one_kron_mul_insR_mulVec`, `kron_one_mul_insL_mulVec`: `(1 ⊗ j)(1 ⊗ |z⟩) = 1 ⊗ |j z⟩` and `(j ⊗ 1)(|z⟩ ⊗ 1) = |j z⟩ ⊗ 1`;
  `GoodAt` (the lift passes the vector `u` of `𝒩 ⊗ T`) is that of `Section15CutsLiftIntertwiner`.
* `endpoint_core`: for a passage `R` with the laws of a lift and commuting with the projection `ν⁻¹ j j^*` of a map
  `j` of bimodules with `j^* j = ν`, the compression `β = ν⁻¹ (j^* ⊗ 1) R (1 ⊗ j)` satisfies `R (1 ⊗ j) = (j ⊗ 1) β`,
  and the lift passes `j z` exactly when `β (1 ⊗ |z⟩) = P (|z⟩ ⊗ 1)`.
* `realisation_longer`: **(10b), (11b)**: the realisation of a lift read out of its string at a place of any list
  algebra is a realisation, with realisable idempotent range projection commuting with the two actions, and its adjoint
  intertwines the actions; `bundle_realisation`: the bundles at the second numbers of `𝒪 ⊗ 𝒪'`.
* `endpoint`: **the passage through the realised bundles**: `R_{X,T} (1 ⊗ j) = (j ⊗ 1) β` with `β = c_{X,Y}`, and
  the lift of `X` passes `j z` exactly when `β (1 ⊗ |z⟩) = P (|z⟩ ⊗ 1)`; `bundle_endpoint`: at two bundles.

Paper: Lemma 15.67 (the projection rule with the larger numbering); (10b), (11b), (15.liftcross); Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Insertions of a vector -/

section Ins

variable {L Dd : Type} [Fintype L] [DecidableEq L] [Fintype Dd] [DecidableEq Dd]

theorem one_kron_mul_insR_mulVec {B : Type} [Fintype B] [DecidableEq B] (j : Matrix Dd B ℂ) (z : B → ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ j) * insR (V := L) z = insR (V := L) (j *ᵥ z) := by
  ext ⟨x, e⟩ y
  simp only [insR, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

theorem kron_one_mul_insL_mulVec {B : Type} [Fintype B] [DecidableEq B] (j : Matrix Dd B ℂ) (z : B → ℂ) :
    (j ⊗ₖ (1 : Matrix L L ℂ)) * insL (V := L) z = insL (V := L) (j *ᵥ z) := by
  ext ⟨e, x⟩ y
  simp only [insL, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

end Ins

/-! ### The endpoint, the algebra -/

section Core

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {L₁ L₂ S : Type} [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] [Fintype S] [DecidableEq S]

/-- **The passage through a realised bimodule** (the algebra): let `R : L₁ ⊗ S → S ⊗ L₁` be a passage with the laws of
a lift, commuting with the projection `ν⁻¹ j j^*` of a map `j : L₂ → S` of bimodules with `j^* j = ν`, `ν ≠ 0`, and let
`β = ν⁻¹ (j^* ⊗ 1) R (1 ⊗ j)`. Then `R (1 ⊗ j) = (j ⊗ 1) β`, `β` is unchanged by the balance `P_{L₁,L₂}`, and for every
vector `z` of `L₂`: `R (1 ⊗ |j z⟩) = P_{S,L₁} (|j z⟩ ⊗ 1)` exactly when `β (1 ⊗ |z⟩) = P_{L₂,L₁} (|z⟩ ⊗ 1)`. -/
theorem endpoint_core (l₁ r₁ : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ) (l₂ r₂ : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ)
    (aL aR : (F.Tup sort → ℂ) → Matrix S S ℂ) (hr₁ : IsRightActionOf sort r₁) (haL : IsLeftActionOf sort aL)
    (R : Matrix (S × L₁) (L₁ × S) ℂ) (j : Matrix S L₂ ℂ) (ν : ℝ) (hν : ν ≠ 0)
    (hRR : Rᴴ * R = balanceWith sort r₁ aL) (hRR' : R * Rᴴ = balanceWith sort aR l₁)
    (hRl : ∀ η, R * (l₁ η ⊗ₖ (1 : Matrix S S ℂ)) = (aL η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R)
    (hRr : ∀ η, R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ aR η) = ((1 : Matrix S S ℂ) ⊗ₖ r₁ η) * R)
    (hRE : R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (j * jᴴ))) = (((ν : ℂ)⁻¹ • (j * jᴴ)) ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R)
    (hiso : jᴴ * j = (ν : ℂ) • 1)
    (hl : ∀ η, j * l₂ η = aL η * j) (hr : ∀ η, j * r₂ η = aR η * j)
    (hl' : ∀ η, jᴴ * aL η = l₂ η * jᴴ) (hr' : ∀ η, jᴴ * aR η = r₂ η * jᴴ) :
    let β : Matrix (L₂ × L₁) (L₁ × L₂) ℂ := (ν : ℂ)⁻¹ • ((jᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ j))
    R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ j) = (j ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * β ∧
    β * balanceWith sort r₁ l₂ = β ∧
    ∀ z : L₂ → ℂ, (R * insR (V := L₁) (j *ᵥ z) = balanceWith sort aR l₁ * insL (V := L₁) (j *ᵥ z) ↔
      β * insR (V := L₁) z = balanceWith sort r₂ l₁ * insL (V := L₁) z) := by
  intro β
  obtain ⟨hcc, -, -, hRc⟩ := cross_laws l₁ r₁ l₂ r₂ aL aR hr₁ haL R j ν hν hRR hRR' hRl hRr hRE hiso hl hr hl' hr'
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  -- `R (1 ⊗ j) = R (1 ⊗ j) P_{L₁,L₂}`
  have hRP : R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ j) =
      R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ j) * balanceWith sort r₁ l₂ := by
    rw [Matrix.mul_assoc, balanceWith_intertwine_right r₁ aL l₂ j (fun g => hl _), ← Matrix.mul_assoc,
      mul_balance_of_gram R _ hRR (balanceWith_idem hr₁ haL)]
  have h1 : R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ j) = (j ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * β := by
    rw [hRP]; exact hRc
  have h2 : β * balanceWith sort r₁ l₂ = β := by
    simp only [β, Matrix.smul_mul]
    rw [Matrix.mul_assoc _ R, Matrix.mul_assoc, ← hRP]
  refine ⟨h1, h2, fun z => ?_⟩
  have hjj : (jᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (j ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) = (ν : ℂ) • 1 := by
    rw [← Matrix.mul_kronecker_mul, hiso, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hL : R * insR (V := L₁) (j *ᵥ z) = (j ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (β * insR (V := L₁) z) := by
    rw [← one_kron_mul_insR_mulVec, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have hRt : balanceWith sort aR l₁ * insL (V := L₁) (j *ᵥ z) =
      (j ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (balanceWith sort r₂ l₁ * insL (V := L₁) z) := by
    rw [← kron_one_mul_insL_mulVec, ← Matrix.mul_assoc, ← balanceWith_intertwine_left r₂ aR l₁ j (fun g => hr _),
      Matrix.mul_assoc]
  rw [hL, hRt]
  constructor
  · intro h
    have e := congrArg (fun Z => (ν : ℂ)⁻¹ • ((jᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * Z)) h
    simp only [← Matrix.mul_assoc, hjj, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hν',
      one_smul] at e
    exact e
  · intro h; rw [h]

end Core

/-! ### At the shores -/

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

namespace Corner

section Shores

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **(10b), (11b): the realisation of a lift on a string of legs over a list algebra.** At a place `p` of any list
algebra of the coarse classes (in particular a longer one, `𝒪 ⊗ 𝒪'` or `𝒩₀ ⊗ 𝒪`), the realisation `j` of the lift of an
object of grade zero read out of its string, with `ν` the scale of the place, is a realisation: `j^* j = ν`, `ν > 0`,
`j` commutes with the two actions and `π = ν⁻¹ j j^*` is realisable; `π` is idempotent and commutes with the two
actions of the list algebra on `𝒩 ⊗ T`, and `j^*` intertwines the actions. -/
theorem realisation_longer {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
    {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
    (Y : Lifted X) :
    let j := realOf (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) Y
    let ν := placeScale pair X.word
    IsRealisation Y (wordLen X.word) j ν ∧
      ((ν : ℂ)⁻¹ • (j * jᴴ)) * ((ν : ℂ)⁻¹ • (j * jᴴ)) = (ν : ℂ)⁻¹ • (j * jᴴ) ∧
      ∀ η : (shoreFamily M).Tup sort → ℂ,
        ((ν : ℂ)⁻¹ • (j * jᴴ)) * adjLeft (shoreFamily M) sort η =
            adjLeft (shoreFamily M) sort η * ((ν : ℂ)⁻¹ • (j * jᴴ)) ∧
          jᴴ * adjLeft (shoreFamily M) sort η = Y.Λ.bim.l η * jᴴ ∧
          ((ν : ℂ)⁻¹ • (j * jᴴ)) * adjRight (shoreFamily M) sort
              ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))) η =
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))) η *
              ((ν : ℂ)⁻¹ • (j * jᴴ)) ∧
          jᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))) η =
            Y.Λ.bim.r η * jᴴ := by
  intro j ν
  have hR := pair_hR M xfer roots conj keep positive
  have hC := pair_hC M xfer roots conj keep positive
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hp Y Yw
  have hrd := bothSides_stringReadout M xfer roots conj keep positive d hp hex.2
  have hrng := bothSides_realisation_range M xfer roots conj keep positive d hp hR hC Y Yw il hp hrd hil
  have h : IsRealisation Y (wordLen X.word) j ν := hrng.2.1.1
  exact ⟨h, realisation_idem j ν (ne_of_gt h.1) h.2.1, fun η => realisation_comm h η⟩

/-- **The passage of a lift through a realised lift** (paragraph *The projection rule with the larger numbering* of
Lemma 15.67). Let `Y₁` be the lift of an object of grade zero at a place `pc₁`, `Y` the lift
of an object of grade zero at a place `p` of the same list algebra, `j` its realisation and `ν` its scale (as in
`realisation_longer`), and `β = c_{X,Y} = ν⁻¹ (j^* ⊗ 1) R_{X,T} (1 ⊗ j)` (15.liftcross), `T = (Vᵛ V Vᵛ V)^n`. Then
`R_{X,T} (1 ⊗ j) = (j ⊗ 1) β` (by (L4) for `π = ν⁻¹ j j^*`), `β` is unchanged by the balance of `X^♮ ⊗_𝒩 Y^♮`, and
for every vector `z` of `Y^♮` the lift of `X` passes `j z` exactly when `β (1 ⊗ |z⟩) = P (|z⟩ ⊗ 1)`. -/
theorem endpoint (lxfer : LocalToFine D period M.X hl hr) {pc₁ p : (shoreFamily M).Tup sort → ℂ}
    (hpc₁ : IsPlace M sort pc₁)
    {FP₁ : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc₁ (padded T)}
    {X₁ : GradeZeroRange M d sort pc₁ FP₁} (Y₁ : Lifted X₁) (hp : IsPlace M sort p)
    {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
    (Y : Lifted X) :
    let j := realOf (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) Y
    let ν := placeScale pair X.word
    let β := liftCross Y₁ Y (wordLen X.word) j ν
    Y₁.R (realPow (wordLen X.word)) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ j) =
        (j ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * β ∧
      β * balanceWith sort Y₁.Λ.bim.r Y.Λ.bim.l = β ∧
      ∀ z : Y.Λ.L → ℂ, (GoodAt Y₁ (realPow (wordLen X.word)) (j *ᵥ z) ↔
        β * insR (V := Y₁.Λ.L) z = balanceWith sort Y.Λ.bim.r Y₁.Λ.bim.l * insL (V := Y₁.Λ.L) z) := by
  intro j ν β
  obtain ⟨h, -, -⟩ := realisation_longer M xfer roots conj keep positive d hp Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc₁ Y₁
  obtain ⟨hRR, hRR', hRl, hRr, -⟩ := Y₁.isPass (realPow (wordLen X.word))
  exact endpoint_core Y₁.Λ.bim.l Y₁.Λ.bim.r Y.Λ.bim.l Y.Λ.bim.r (adjLeft (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))))
    Y₁.Λ.bim.isRightActionOf isLeftActionOf_adjLeft (Y₁.R (realPow (wordLen X.word))) j ν (ne_of_gt h.1)
    hRR hRR' hRl hRr (relRule_realisation hL4 h) h.2.1 (fun η => (h.2.2.1 η).1) (fun η => (h.2.2.1 η).2)
    (fun η => (realisation_comm h η).2.1) (fun η => (realisation_comm h η).2.2.2)

end Shores

section Bundles

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **(10b), (11b) for the bundles**: the realisation of a bundle, its lift at the second numbers of `𝒪 ⊗ 𝒪'` read out
of its string, is a realisation with idempotent range projection commuting with the two actions of `𝒪 ⊗ 𝒪'`. -/
theorem bundle_realisation :
    let j := realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
      (bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second
    let ν := placeScale pair B'.X.word
    IsRealisation B'.second (wordLen B'.X.word) j ν ∧
      ((ν : ℂ)⁻¹ • (j * jᴴ)) * ((ν : ℂ)⁻¹ • (j * jᴴ)) = (ν : ℂ)⁻¹ • (j * jᴴ) :=
  let h := realisation_longer M xfer roots conj keep positive d (pairPlace₂ M hpc) B'.second
  ⟨h.1, h.2.1⟩

/-- **The passage of a bundle through another, at the realisation of the second** (Lemma 15.57, at two
bundles): `R_{X,T} (1 ⊗ j) = (j ⊗ 1) c_{X,Y}` for the lift of `X` at the first numbers and the
realisation `j` of `Y` at the second (`c_{X,Y}` is `bundleLiftCross`), and the lift of `X` passes `j z` exactly when
`c_{X,Y} (1 ⊗ |z⟩) = P (|z⟩ ⊗ 1)`. -/
theorem bundle_endpoint (lxfer : LocalToFine D period M.X hl hr) :
    let Y₂ := B'.second
    let n := wordLen (pairLonger₂ M xfer roots conj keep positive d hpc B'.X).word
    let j := realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
      (bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) Y₂
    let β := liftCross B.first Y₂ n j (placeScale pair (pairLonger₂ M xfer roots conj keep positive d hpc B'.X).word)
    B.first.R (realPow n) * ((1 : Matrix B.first.Λ.L B.first.Λ.L ℂ) ⊗ₖ j) =
        (j ⊗ₖ (1 : Matrix B.first.Λ.L B.first.Λ.L ℂ)) * β ∧
      β * balanceWith bundleSort4 B.first.Λ.bim.r Y₂.Λ.bim.l = β ∧
      ∀ z : Y₂.Λ.L → ℂ, (GoodAt B.first (realPow n) (j *ᵥ z) ↔
        β * insR (V := B.first.Λ.L) z = balanceWith bundleSort4 Y₂.Λ.bim.r B.first.Λ.bim.l * insL (V := B.first.Λ.L) z) :=
  endpoint M xfer roots conj keep positive d lxfer (pairPlace₁ M hpc) B.first (pairPlace₂ M hpc) B'.second

/-- The passage `c_{X,Y}` of `bundle_endpoint` is the passage `bundleLiftCross` of Lemma 15.57. -/
theorem bundleLiftCross_eq_liftCross :
    bundleLiftCross M xfer roots conj keep positive d B B' =
      liftCross B.first B'.second (wordLen B'.X.word)
        (realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
          (bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second)
        (placeScale pair B'.X.word) := rfl

end Bundles

end Corner

end SymPlGH.Paper.Section15Steps
