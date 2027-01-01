module

public import SymPlGH.Paper.Section15StepsBundlesPairLong
public import SymPlGH.Paper.Section15StepsBundlesPairReadout
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15StepsBundlesBraidBlockIso
public import SymPlGH.Paper.Section15StepsBundlesBraidBlockRealisable
public import SymPlGH.Paper.Section15StepsBundlesRenumberLift
public import SymPlGH.Paper.Section15StepsBundlesBraidMoves
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable
public import SymPlGH.Paper.Section15StepsBundlesBraidSymmetry
public import SymPlGH.Paper.Section15StepsLiftsCrossLaws
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsConcrete
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteFinal

/-!
# Section 15.11, Lemma 15.57: one bundle passes another

Take the list algebra `𝒪 ⊗ 𝒪'` with two numbers of each kind (sorts `appendSort bundleSort bundleSort`), the place `p₁`
at the first numbers (constant on the second) and the place `p₂ = β p₁` at the second numbers, `β` the block braid. The
lift of `X` at `p₁` is the lift over the longer lists (Lemma 15.56, `longerPlaceLift`), on `X̲ ⊗ 𝒪'`; the lift of `Y`
at `p₂` is the lift of `Y` at `p₁` renumbered by `β` (`PlaceLift.renumber`), on `Y̲ ⊗ 𝒪'`. Their product over
`𝒪 ⊗ 𝒪'` is `X̲ ⊗ Y̲` through the isometry `J_{X,Y}` (`pairJ`, `bundlePairJ`), and the passage of one bundle through the
other is the passage of the two lifts (15.liftcross) read through these identifications:
`R̲_{X,Y} = J_{Y,X}^* c_{X,Y} J_{X,Y}` (`bundleCross`).

* `pairBraid`, `pairPlace₁`, `pairPlace₂`, `BundleObject`, `pairLonger`, `pairLonger₂`;
* `pairX₁`, `pairX₂`: the lift at the first numbers and the renumbered lift at the second;
* `BundleData` (with `base`, `first`, `second`): a bundle with its lifts;
* `bundlePairIso`: `J_{X,Y}`; `bundleLiftCross`: `c_{X,Y}`;
* `bundleCross`: `R̲_{X,Y}`;
* `compress_partialIso_unitary`, `compress_partialIso_inverse`, `liftCross_renumber_swap`: the algebra;
* `bundlePairIso_spec`: `J_{X,Y}` is an isometry onto `X^♮₁ ⊗_{𝒪 ⊗ 𝒪'} Y^♮₂`;
* `bundle_balance_swap`, `Corner.bundleLiftCross_laws`, `Corner.bundleLiftCross_swap`;
* `Corner.bundleCross_unitary`, `Corner.bundleCross_inverse`: **`R̲_{X,Y}` is unitary and `R̲_{Y,X} R̲_{X,Y} = 1`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

section Compress

/-- The passage read through a realisation, with the realisation carried by a self-adjoint unitary `W`. -/
theorem liftCross_conj_core {A' L₁ L₂ : Type} [Fintype A'] [DecidableEq A'] [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂] (ρ : Matrix A' L₂ ℂ) (W : Matrix A' A' ℂ) (hW : Wᴴ = W)
    (R : Matrix (A' × L₁) (L₁ × A') ℂ) :
    ((W * ρ)ᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ (W * ρ)) =
      (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * ((W ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ Wᴴ)) *
        ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) := by
  rw [conjTranspose_mul, hW]
  rw [show (ρᴴ * W) ⊗ₖ (1 : Matrix L₁ L₁ ℂ) = (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (W ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) by
      rw [← mul_kronecker_mul, Matrix.mul_one],
    show (1 : Matrix L₁ L₁ ℂ) ⊗ₖ (W * ρ) = ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ W) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) by
      rw [← mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

variable {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
  [Fintype B'] [DecidableEq B']

theorem iso_range_idem (J : Matrix A B ℂ) (hJ : Jᴴ * J = 1) : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
  rw [show J * Jᴴ * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ by simp only [Matrix.mul_assoc], hJ, Matrix.mul_one]

/-- A partial isometry with source projection `J J^*` vanishes off it: `c J J^* = c`. -/
theorem partialIso_mul_source (J : Matrix A B ℂ) (c : Matrix A' A ℂ) (hJ : Jᴴ * J = 1) (hc : cᴴ * c = J * Jᴴ) :
    c * (J * Jᴴ) = c := by
  have hP := iso_range_idem J hJ
  have hPh : (J * Jᴴ)ᴴ = J * Jᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have e : (c - c * (J * Jᴴ))ᴴ * (c - c * (J * Jᴴ)) =
      cᴴ * c - cᴴ * c * (J * Jᴴ) - (J * Jᴴ) * (cᴴ * c) + (J * Jᴴ) * (cᴴ * c) * (J * Jᴴ) := by
    rw [conjTranspose_sub, conjTranspose_mul, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have h0 : (c - c * (J * Jᴴ))ᴴ * (c - c * (J * Jᴴ)) = 0 := by
    rw [e, hc]
    simp only [hP]
    abel
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h0)).symm

/-- **A partial isometry read through isometries onto its source and its range is unitary.** -/
theorem compress_partialIso_unitary (J : Matrix A B ℂ) (K : Matrix A' B' ℂ) (c : Matrix A' A ℂ) (hJ : Jᴴ * J = 1)
    (hK : Kᴴ * K = 1) (hc₁ : cᴴ * c = J * Jᴴ) (hc₂ : c * cᴴ = K * Kᴴ) :
    (Kᴴ * c * J)ᴴ * (Kᴴ * c * J) = 1 ∧ (Kᴴ * c * J) * (Kᴴ * c * J)ᴴ = 1 := by
  constructor
  · have e1 : (Kᴴ * c * J)ᴴ * (Kᴴ * c * J) = Jᴴ * (cᴴ * (K * Kᴴ) * c) * J := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, ← hc₂, show cᴴ * (c * cᴴ) * c = (cᴴ * c) * (cᴴ * c) by simp only [Matrix.mul_assoc], hc₁,
      iso_range_idem J hJ, show Jᴴ * (J * Jᴴ) * J = (Jᴴ * J) * (Jᴴ * J) by simp only [Matrix.mul_assoc], hJ,
      Matrix.one_mul]
  · have e1 : (Kᴴ * c * J) * (Kᴴ * c * J)ᴴ = Kᴴ * (c * (J * Jᴴ) * cᴴ) * K := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, ← hc₁, show c * (cᴴ * c) * cᴴ = (c * cᴴ) * (c * cᴴ) by simp only [Matrix.mul_assoc], hc₂,
      iso_range_idem K hK, show Kᴴ * (K * Kᴴ) * K = (Kᴴ * K) * (Kᴴ * K) by simp only [Matrix.mul_assoc], hK,
      Matrix.one_mul]

/-- **Two partial isometries inverse on the source, read through isometries, are inverse.** -/
theorem compress_partialIso_inverse (J : Matrix A B ℂ) (K : Matrix A' B' ℂ) (c : Matrix A' A ℂ) (c' : Matrix A A' ℂ)
    (hJ : Jᴴ * J = 1) (hc₂ : c * cᴴ = K * Kᴴ) (hc₁ : cᴴ * c = J * Jᴴ) (hinv : c' * c = J * Jᴴ) :
    (Jᴴ * c' * K) * (Kᴴ * c * J) = 1 := by
  have hKc : K * Kᴴ * c = c := by
    rw [← hc₂, Matrix.mul_assoc, hc₁, partialIso_mul_source J c hJ hc₁]
  rw [show Jᴴ * c' * K * (Kᴴ * c * J) = Jᴴ * (c' * (K * Kᴴ * c)) * J by simp only [Matrix.mul_assoc], hKc, hinv,
    show Jᴴ * (J * Jᴴ) * J = (Jᴴ * J) * (Jᴴ * J) by simp only [Matrix.mul_assoc], hJ, Matrix.one_mul]

end Compress

section RenumSwap

variable {N : ℕ} {sA : Fin N → Bool} {β : Matrix ((shoreFamily M).Tup sA) ((shoreFamily M).Tup sA) ℂ}
  (hβ : ListIso β) (hH : βᴴ = β) (hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T))
  {pA pA' : (shoreFamily M).Tup sA → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
  {cXA cXB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  {cYA cYB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Yo)
    (Yo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))
  (hcY : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Yo Yo ℂ)) * cYA T =
    cYB T * ((1 : Matrix Yo Yo ℂ) ⊗ₖ renumW β (strType q (padded T))))

include hH in
/-- **Renumbering both lifts by a self-adjoint renumbering does not change their passage**: the passage of `X^♮`
through `Y^♮` renumbered, read through the renumbered realisation, is the passage of `X^♮` renumbered through `Y^♮`. -/
theorem liftCross_renumber_swap (Y₁ : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA)
    (Y₂ : PlaceLift (M := M) (sort := sA) (pc := pA') Yo cYA) (n : ℕ)
    (ρ : Matrix ((shoreFamily M).Tup sA × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCross Y₁ (Y₂.renumber hβ hP hcY) n (renumW β (strType q (realPow n)) * ρ) ν =
      liftCross (Y₁.renumber hβ hP hcX) Y₂ n ρ ν := by
  have hW : (renumW β (strType q (realPow n)))ᴴ = renumW β (strType q (realPow n)) := by
    rw [renumW, conjTranspose_kronecker, conjTranspose_one, hH]
  unfold liftCross
  rw [PlaceLift.renumber_R, conjLR]
  exact congrArg (fun Z => ((ν : ℂ)⁻¹) • Z) (liftCross_conj_core ρ (renumW β (strType q (realPow n))) hW
    (Y₁.R (realPow n)))

end RenumSwap

/-- The block braid of two bundles. -/
abbrev pairBraid : Matrix ((shoreFamily M).Tup bundleSort4) ((shoreFamily M).Tup bundleSort4) ℂ :=
  blockBraid (shoreFamily M) bundleSort bundleSort

/-- The place at the first numbers of `𝒪 ⊗ 𝒪'`. -/
theorem pairPlace₁ (hpc : IsPlace M bundleSort pc) :
    IsPlace M bundleSort4 ((shoreFamily M).appendedConst bundleSort bundleSort pc) :=
  isPlace_appended M bundleSort bundleSort hpc

/-- The place at the second numbers of `𝒪 ⊗ 𝒪'`. -/
theorem pairPlace₂ (hpc : IsPlace M bundleSort pc) :
    IsPlace M bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) :=
  bundleBraid_isPlace M hpc

variable {M} in
/-- The objects of grade zero at the place of `𝒪`. -/
abbrev BundleObject (hpc : IsPlace M bundleSort pc) :=
  GradeZeroRange M d bundleSort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))

/-- The object read over `𝒪 ⊗ 𝒪'` at the place `p₁`. -/
abbrev pairLonger (hpc : IsPlace M bundleSort pc) (X : BundleObject xfer roots conj keep positive d hpc) :
    GradeZeroRange M d bundleSort4 ((shoreFamily M).appendedConst bundleSort bundleSort pc)
      (fun T => Corner.bothSidesFP (N := 2 + (0 + 1)) M xfer roots conj keep positive d bundleSort4
        (pairPlace₁ M hpc) (padded T)) :=
  GradeZeroRange.longer M d bundleSort X (fun T => Corner.bothSidesFP (N := 2 + (0 + 1)) M xfer roots conj keep
    positive d bundleSort4 (pairPlace₁ M hpc) (padded T))

/-- The object read over `𝒪 ⊗ 𝒪'` at the place `p₂`. -/
abbrev pairLonger₂ (hpc : IsPlace M bundleSort pc) (X : BundleObject xfer roots conj keep positive d hpc) :
    GradeZeroRange M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc) (padded T)) :=
  Corner.GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := pairPlace₁ M hpc) (hpB := pairPlace₂ M hpc)
    (pairLonger M xfer roots conj keep positive d hpc X)

section Lifts

variable (hpc : IsPlace M bundleSort pc) (X : BundleObject xfer roots conj keep positive d hpc)
  (hk : (pairLonger M xfer roots conj keep positive d hpc X).KeepsAll)
  {L : Type} [Fintype L] [DecidableEq L]
  (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
    ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
  (hi : iᴴ * i = 1)
  (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))

/-- **The lift of `X` at the first numbers**, on `X̲ ⊗ 𝒪'` (Lemma 15.56). -/
abbrev pairX₁ : Lifted (pairLonger M xfer roots conj keep positive d hpc X) :=
  longerPlaceLift M xfer roots conj keep positive d bundleSort bundleSort hpc X hk i hi hii

/-- **The lift of `X` at the second numbers**: the lift at the first numbers renumbered by the block braid. -/
noncomputable abbrev pairX₂ : Lifted (pairLonger₂ M xfer roots conj keep positive d hpc X) :=
  SymPlGH.Paper.Section15Steps.PlaceLift.renumber (blockBraid_listIso _ bundleSort bundleSort)
    (fun T => ListPassNatural.strPassage (blockBraid_listPassNatural _ bundleSort bundleSort) (shoreKindCharts M) T)
    (fun T => Corner.GradeZeroRange.pass_renumber M xfer roots conj keep positive d
      (blockBraid_listIso _ bundleSort bundleSort) (blockBraid_listPassNatural _ bundleSort bundleSort)
      (pairPlace₁ M hpc) (pairPlace₂ M hpc) rfl (bundleBraid_realisable M xfer conj keep)
      (bundleBraid_adjoint_realisable M xfer conj keep) (pairLonger M xfer roots conj keep positive d hpc X) T)
    (pairX₁ M xfer roots conj keep positive d hpc X hk i hi hii)

end Lifts

variable {M xfer roots conj keep positive d} in
/-- **A bundle**: an object of grade zero at the place of `𝒪`, with an isometry `i` onto the projection of its lift
and the admissibility of the object read over the longer lists. -/
structure BundleData (hpc : IsPlace M bundleSort pc) where
  X : BundleObject xfer roots conj keep positive d hpc
  hk : (pairLonger M xfer roots conj keep positive d hpc X).KeepsAll
  L : Type
  [fin : Fintype L]
  [dec : DecidableEq L]
  i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
    ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ
  hi : iᴴ * i = 1
  hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])

section Data

variable {hpc : IsPlace M bundleSort pc} (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) hpc)

instance BundleData.instFintypeL : Fintype B.L := B.fin
instance BundleData.instDecEqL : DecidableEq B.L := B.dec

/-- **The bundle `X̲`**: the lift over `𝒪` on the range of `i`. -/
abbrev BundleData.base : Lifted B.X :=
  longerBaseLift M xfer roots conj keep positive d (N := 0) bundleSort hpc B.X B.i B.hi B.hii

/-- The lift at the first numbers of `𝒪 ⊗ 𝒪'`. -/
abbrev BundleData.first : Lifted (pairLonger M xfer roots conj keep positive d hpc B.X) :=
  pairX₁ M xfer roots conj keep positive d hpc B.X B.hk B.i B.hi B.hii

/-- The lift at the second numbers of `𝒪 ⊗ 𝒪'`. -/
noncomputable abbrev BundleData.second : Lifted (pairLonger₂ M xfer roots conj keep positive d hpc B.X) :=
  pairX₂ M xfer roots conj keep positive d hpc B.X B.hk B.i B.hi B.hii

/-- **The identification `J_{X,Y} : X̲ ⊗ Y̲ → X^♮₁ ⊗_{𝒪 ⊗ 𝒪'} Y^♮₂`.** -/
noncomputable def bundlePairIso : Matrix ((B.L × (shoreFamily M).Tup bundleSort) × (B'.L × (shoreFamily M).Tup bundleSort))
    (B.L × B'.L) ℂ :=
  pairJ bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l (pairOnesIns bundleSort B.L) (pairOnesIns bundleSort B'.L)
    (bundleFamP B.base.Λ.bim.r) (bundleFamQ B'.base.Λ.bim.l)

/-- **The passage `c_{X,Y}` of the lift of `X` at the first numbers through the lift of `Y` at the second**
(15.liftcross), with the realisation of the second read out of its string at `p₂`. -/
noncomputable def bundleLiftCross :
    Matrix ((B'.L × (shoreFamily M).Tup bundleSort) × (B.L × (shoreFamily M).Tup bundleSort))
      ((B.L × (shoreFamily M).Tup bundleSort) × (B'.L × (shoreFamily M).Tup bundleSort)) ℂ :=
  liftCross B.first B'.second (wordLen B'.X.word)
    (realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
      (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second)
    (placeScale pair B'.X.word)

/-- **The passage `R̲_{X,Y} : X̲ ⊗ Y̲ → Y̲ ⊗ X̲` of one bundle through another** (Lemma 15.57): the passage
`c_{X,Y}` (15.liftcross) of the lift of `X` at the first numbers through the lift of `Y` at the second, read through
`J_{X,Y}` and `J_{Y,X}`: `R̲_{X,Y} = J_{Y,X}^* c_{X,Y} J_{X,Y}`. -/
noncomputable def bundleCross : Matrix (B'.L × B.L) (B.L × B'.L) ℂ :=
  (bundlePairIso M xfer roots conj keep positive d B' B)ᴴ * bundleLiftCross M xfer roots conj keep positive d B B' *
    bundlePairIso M xfer roots conj keep positive d B B'

end Data

section Iso

variable {hpc : IsPlace M bundleSort pc} (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) hpc)

theorem pairBraid_tail (u : (shoreFamily M).Tup bundleSort → ℂ) :
    (pairBraid M)ᴴ *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort u = tailVec (shoreFamily M) bundleSort bundleSort u := by
  have h : pairBraid M *ᵥ tailVec (shoreFamily M) bundleSort bundleSort u =
      (shoreFamily M).appendedConst bundleSort bundleSort u :=
    blockBraid_prependedConst (shoreFamily M) bundleSort bundleSort u
  rw [← h, Matrix.mulVec_mulVec, blockBraid_iso, Matrix.one_mulVec]

theorem pairBraid_ac (v : (shoreFamily M).Tup bundleSort → ℂ) :
    (pairBraid M)ᴴ *ᵥ tailVec (shoreFamily M) bundleSort bundleSort v = (shoreFamily M).appendedConst bundleSort bundleSort v := by
  have h : pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort v =
      tailVec (shoreFamily M) bundleSort bundleSort v :=
    blockBraid_appendedConst (shoreFamily M) bundleSort bundleSort v
  rw [← h, Matrix.mulVec_mulVec, blockBraid_iso, Matrix.one_mulVec]

/-- **`J_{X,Y}` is an isometry onto `X^♮₁ ⊗_{𝒪 ⊗ 𝒪'} Y^♮₂`** (proof of Lemma 15.57). -/
theorem bundlePairIso_spec :
    (bundlePairIso M xfer roots conj keep positive d B B')ᴴ * bundlePairIso M xfer roots conj keep positive d B B' = 1 ∧
      bundlePairIso M xfer roots conj keep positive d B B' * (bundlePairIso M xfer roots conj keep positive d B B')ᴴ =
        balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hrt, -, -, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  obtain ⟨-, hlt', hla', -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.hk
    B'.i B'.hi B'.hii
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B'.X B'.hk B'.i B'.hi B'.hii
  have hla2 : ∀ a, B'.second.Λ.bim.l ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) =
      passLeftAct ((shoreFamily M).frameMul bundleSort)
        (longTau M bundleSort bundleSort (longerPassN M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X)
          B'.i) (Pi.single a 1) := by
    intro a
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) = _
    rw [pairBraid_tail]
    exact hlt' _
  have hlt2 : ∀ b, B'.second.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) =
      B'.base.Λ.bim.l (Pi.single b 1) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) := by
    intro b
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) = _
    rw [pairBraid_ac]
    exact hla' _
  exact bundlePairJ hM B.first.Λ.bim.isRightActionOf B'.second.Λ.bim.isLeftActionOf B.base.Λ.bim.isRightActionOf
    B'.base.Λ.bim.isLeftActionOf (bimod_r_point_herm hM B.base.Λ.bim) (bimod_l_point_herm hM B'.base.Λ.bim)
    ⟨hτ.2, hτ.1⟩
    (fun x o x' q => pairUR_long_apply bundleSort bundleSort B.first.Λ.bim.isRightActionOf B.base.Λ.bim.r
      (fun b => hrt _) (fun a => hra _) x o x' q)
    (fun p q y' => pairUL_long_apply bundleSort B'.second.Λ.bim.isLeftActionOf _ B'.base.Λ.bim.l hla2 hlt2 p q y')

end Iso

/-- **The block braid of two equal blocks is self-adjoint**: braiding the blocks twice is the identity. -/
theorem blockBraid_self_herm {N : ℕ} (s : Fin N → Bool) :
    (blockBraid (shoreFamily M) s s)ᴴ = blockBraid (shoreFamily M) s s := by
  rw [blockBraid, conjTranspose_submatrix]
  congr 1
  exact (framePassage_tupCarrier_symm (shoreFamily M) s s).symm

section Balance

/-- **Renumbering the right action is renumbering the left action** in the product over the lists, for a
self-adjoint renumbering. -/
theorem balanceWith_renum_swap {N : ℕ} {sA : Fin N → Bool} {β : Matrix ((shoreFamily M).Tup sA) ((shoreFamily M).Tup sA) ℂ}
    (hβ : ListIso β) (hH : βᴴ = β) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r : ((shoreFamily M).Tup sA → ℂ) → Matrix X X ℂ) (l : ((shoreFamily M).Tup sA → ℂ) → Matrix Y Y ℂ)
    (er : ∀ η, r (βᴴ *ᵥ η) = ∑ a, η a • r (βᴴ *ᵥ Pi.single a 1)) (el : ∀ η, l η = ∑ a, η a • l (Pi.single a 1)) :
    balanceWith sA (fun η => r (βᴴ *ᵥ η)) l = balanceWith sA r (fun η => l (βᴴ *ᵥ η)) := by
  have h := balanceWith_renum hβ (rB := fun η => r (βᴴ *ᵥ η)) (lB := l) er el (1 : Matrix X X ℂ)
    (1 : Matrix Y Y ℂ) (rA := r) (lA := fun η => l (βᴴ *ᵥ η))
    (fun η => by
      show 1 * r η = r (βᴴ *ᵥ (β *ᵥ η)) * 1
      rw [Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one])
    (fun η => by
      show 1 * l (βᴴ *ᵥ η) = l (β *ᵥ η) * 1
      rw [hH, Matrix.one_mul, Matrix.mul_one])
  rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at h
  exact h

variable {hpc : IsPlace M bundleSort pc} (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) hpc)

/-- **The product of the lift of `Y` at the second numbers and that of `X` at the first is the product of the lift
of `Y` at the first numbers and that of `X` at the second**: renumbering both by the block braid. -/
theorem bundle_balance_swap :
    balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l =
      balanceWith bundleSort4 B'.first.Λ.bim.r B.second.Λ.bim.l :=
  balanceWith_renum_swap M (blockBraid_listIso (shoreFamily M) bundleSort bundleSort) (blockBraid_self_herm M bundleSort)
    B'.first.Λ.bim.r B.first.Λ.bim.l (B'.second.Λ.bim.isRightActionOf).expand (B.first.Λ.bim.isLeftActionOf).expand

end Balance

namespace Corner

section Final

include xfer roots conj keep positive in
/-- The contraction at one number passes the passages of the fine classes of rows (Lemma 15.42). -/
theorem pair_hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0) :=
  stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)

include xfer roots conj keep positive in
/-- The contraction at one number passes the passages of the fine classes of columns (Lemma 15.42). -/
theorem pair_hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M) :=
  colCut_capConcat_place M xfer roots conj keep positive

/-- **The realisation read out of the string of an object is a realisation of its lift** (Lemma 15.46), at a place
of `𝒪 ⊗ 𝒪'`. -/
theorem pair_placeRealisation {p : (shoreFamily M).Tup bundleSort4 → ℂ} (hp : IsPlace M bundleSort4 p)
    {X : GradeZeroRange M d bundleSort4 p (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 hp (padded T))}
    (Y : Lifted X) :
    IsRealisation Y (wordLen X.word)
      (realOf (placeReadout M d bundleSort4 p (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 hp)) Y)
      (placeScale pair X.word) := by
  have hR := pair_hR M xfer roots conj keep positive
  have hC := pair_hC M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hp Y Yw
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d hp hex.2
  have hrng := Corner.bothSides_realisation_range M xfer roots conj keep positive d hp hR hC Y Yw il hp hrd hil
  exact hrng.2.1.1

variable {hpc : IsPlace M bundleSort pc} (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) hpc)

/-- **`c_{X,Y}` is a partial isometry from `X^♮₁ ⊗ Y^♮₂` onto `Y^♮₂ ⊗ X^♮₁`** (Lemma 15.47). -/
theorem bundleLiftCross_laws (lxfer : LocalToFine D period M.X hl hr) :
    (bundleLiftCross M xfer roots conj keep positive d B B')ᴴ * bundleLiftCross M xfer roots conj keep positive d B B' =
        balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l ∧
      bundleLiftCross M xfer roots conj keep positive d B B' * (bundleLiftCross M xfer roots conj keep positive d B B')ᴴ =
        balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l := by
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive (pairPlace₁ M hpc) B.first
  obtain ⟨h1, h2, -, -⟩ := liftCross_laws B.first B'.second hL4 _ _ _
    (pair_placeRealisation M xfer roots conj keep positive d (pairPlace₂ M hpc) B'.second)
  exact ⟨h1, h2⟩

/-- **Lemma 15.57, one bundle passes another by a unitary**: `R̲_{X,Y}` is unitary. -/
theorem bundleCross_unitary (lxfer : LocalToFine D period M.X hl hr) :
    (bundleCross M xfer roots conj keep positive d B B')ᴴ * bundleCross M xfer roots conj keep positive d B B' = 1 ∧
      bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ = 1 := by
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B B'
  obtain ⟨hK, hKK⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  obtain ⟨hc1, hc2⟩ := bundleLiftCross_laws M xfer roots conj keep positive d B B' lxfer
  rw [bundle_balance_swap M xfer roots conj keep positive d B B', ← hKK] at hc2
  rw [← hJJ] at hc1
  exact compress_partialIso_unitary _ _ _ hJ hK hc1 hc2

theorem renumW_pairBraid_herm (Y : Type) [Fintype Y] [DecidableEq Y] :
    (renumW (pairBraid M) Y)ᴴ = renumW (pairBraid M) Y := by
  rw [renumW, conjTranspose_kronecker, conjTranspose_one, blockBraid_self_herm]

/-- **The passage of the lift of `Y` at the first numbers through that of `X` at the second is the passage of the
lift of `Y` at the second numbers through that of `X` at the first**: renumbering both lifts by the block braid does not
change the passage (the realisations read out of the strings are renumbered alike). -/
theorem bundleLiftCross_swap :
    bundleLiftCross M xfer roots conj keep positive d B' B =
      liftCross B'.second B.first (wordLen B.X.word)
        (realOf (placeReadout M d bundleSort4 ((shoreFamily M).appendedConst bundleSort bundleSort pc)
          (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₁ M hpc))) B.first)
        (placeScale pair B.X.word) := by
  have h := realOf_renumber M xfer roots conj keep positive d (blockBraid_listIso (shoreFamily M) bundleSort bundleSort)
    (blockBraid_listPassNatural (shoreFamily M) bundleSort bundleSort) (pairPlace₁ M hpc) (pairPlace₂ M hpc)
    (bundleBraid_realisable M xfer conj keep) (bundleBraid_adjoint_realisable M xfer conj keep)
    (pairLonger M xfer roots conj keep positive d hpc B.X) B.first
  unfold bundleLiftCross
  erw [h]
  exact liftCross_renumber_swap M (blockBraid_listIso (shoreFamily M) bundleSort bundleSort)
    (blockBraid_self_herm M bundleSort) _ _ _ B'.first B.first _ _ _

/-- **Lemma 15.57, the two passages of two bundles are inverse**: `R̲_{Y,X} R̲_{X,Y} = 1`, from (15.liftsymm) at the two
places of `𝒪 ⊗ 𝒪'`, the passage of `Y` through `X` being renumbered by the block braid. -/
theorem bundleCross_inverse (lxfer : LocalToFine D period M.X hl hr) :
    bundleCross M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' = 1 := by
  have hR := pair_hR M xfer roots conj keep positive
  have hC := pair_hC M xfer roots conj keep positive
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B B'
  obtain ⟨hK, hKK⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  obtain ⟨hc1, hc2⟩ := bundleLiftCross_laws M xfer roots conj keep positive d B B' lxfer
  rw [bundle_balance_swap M xfer roots conj keep positive d B B', ← hKK] at hc2
  have hp1 := pairPlace₁ M hpc
  have hp2 := pairPlace₂ M hpc
  have hex1 := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp1
  have hex2 := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp2
  have hinv := bothSides_liftCross_inverse M xfer roots conj keep positive d hR hC lxfer hp1 hp2 B.first B'.second
    hp1 hp2 (Corner.bothSides_stringReadout M xfer roots conj keep positive d hp1 hex1.2)
    (Corner.bothSides_stringReadout M xfer roots conj keep positive d hp2 hex2.2)
  have hinv' : bundleLiftCross M xfer roots conj keep positive d B' B *
      bundleLiftCross M xfer roots conj keep positive d B B' =
      balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l := by
    rw [bundleLiftCross_swap M xfer roots conj keep positive d B B']
    exact hinv
  rw [← hJJ] at hc1 hinv'
  exact compress_partialIso_inverse _ _ _ _ hJ hc2 hc1 hinv'

end Final

end Corner

end SymPlGH.Paper.Section15Steps
