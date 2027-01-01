module

public import SymPlGH.Paper.Section15StepsBundlesWireLemma
public import SymPlGH.Paper.Section15StepsBundlesLongerListsAssembled

/-!
# Section 15.11, Lemma 15.57: the passages of the coarse label wires are natural for the lifted maps

For a map `f : X → X₁` of `𝔉₀` between objects of grade zero at the place of `𝒩`, with its lift `f^♮` over `𝒩`, the
lift of `f` over the longer lists `𝒩 ⊗ ℛ` is `f^♮ ⊗ 1` (Lemma 15.56(d)). It is a map of bimodules, so it commutes with
the left action of `ℛ`, which carries `ρ` past the lift by the passage `τ` (Lemma 15.56(a)); read on `x ⊗ 𝟙` this is
the naturality of `τ`: `τ_{X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) τ_X`. For the bundles (`ℛ = ![b]`) these are the passages `τ_b` of
the coarse codes through the bundles, natural for the maps `f̲`.

* `commutesPass_of_passLeftAct`: a map that commutes with the left actions through two passages commutes with the
  passages;
* `longTau_natural`: the passage `τ` of the further lists is natural for the lifted maps of `𝔉₀`;
* `bundleTau_natural`: **Lemma 15.57, the passages `τ_b` of the coarse codes through the bundles commute with the maps
  `f̲`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W W₁ R : Type} [Fintype W] [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype R] [DecidableEq R]

/-- **A map that commutes with the left actions through two passages commutes with the passages**: if
`(f ⊗ 1) l_Ψ(δ_a) = l_{Ψ₁}(δ_a) (f ⊗ 1)` for every point `a`, the product having a unit on the right, then
`Ψ₁ (1 ⊗ f) = (f ⊗ 1) Ψ`. -/
theorem commutesPass_of_passLeftAct (m : Matrix R (R × R) ℂ)
    (hu : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (Ψ : Matrix (W × R) (R × W) ℂ) (Ψ₁ : Matrix (W₁ × R) (R × W₁) ℂ) (f : Matrix W₁ W ℂ)
    (h : ∀ a, (f ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ (Pi.single a 1) =
      passLeftAct m Ψ₁ (Pi.single a 1) * (f ⊗ₖ (1 : Matrix R R ℂ))) :
    Ψ₁ * ((1 : Matrix R R ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix R R ℂ)) * Ψ := by
  ext ⟨w, b⟩ ⟨a, v⟩
  have e : ∑ r', ((f ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ (Pi.single a 1)) (w, b) (v, r') =
      ∑ r', (passLeftAct m Ψ₁ (Pi.single a 1) * (f ⊗ₖ (1 : Matrix R R ℂ))) (w, b) (v, r') := by
    rw [h a]
  have hl : ∀ r', ((f ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ (Pi.single a 1)) (w, b) (v, r') =
      ∑ u, f w u * passLeftAct m Ψ (Pi.single a 1) (u, b) (v, r') := by
    intro r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Matrix.kroneckerMap_apply, Ne.symm hc])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have hr : ∀ r', (passLeftAct m Ψ₁ (Pi.single a 1) * (f ⊗ₖ (1 : Matrix R R ℂ))) (w, b) (v, r') =
      ∑ u, passLeftAct m Ψ₁ (Pi.single a 1) (w, b) (u, r') * f u v := by
    intro r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single r' (fun c _ hc => by simp [Matrix.kroneckerMap_apply, hc])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  simp only [hl, hr] at e
  rw [Finset.sum_comm] at e
  conv_rhs at e => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, passLeftAct_unit m hu] at e
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e1 : ∑ x, ∑ y, Ψ₁ (w, b) (x, y) * ((1 : Matrix R R ℂ) ⊗ₖ f) (x, y) (a, v) =
      ∑ u, Ψ₁ (w, b) (a, u) * f u v := by
    refine (Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)).trans ?_
    · simp [Matrix.kroneckerMap_apply, hc]
    · simp [Matrix.kroneckerMap_apply]
  have e2 : ∑ x, ∑ y, (f ⊗ₖ (1 : Matrix R R ℂ)) (w, b) (x, y) * Ψ (x, y) (a, v) =
      ∑ u, f w u * Ψ (u, b) (a, v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Matrix.kroneckerMap_apply, Ne.symm hc])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  rw [e1, e2]
  exact e.symm

end Generic

section Longer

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **The passage `τ` of the further lists through the lift is natural for the lifted maps of `𝔉₀`**: for a map
`f : X → X₁` of `𝔉₀` with its lift `f^♮` over `𝒩`, `τ_{X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) τ_X`. -/
theorem longTau_natural (hpc : IsPlace M s pc)
    (X X₁ : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L L₁ : Type} [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₁ : Matrix (X₁.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₁.pass []))
    {f : Matrix X₁.Xo X.Xo ℂ} (hf : F0Map X X₁ f) (fl : Matrix L₁ L ℂ)
    (hfl : IsLiftOf (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii)
      (longerBaseLift M xfer roots conj keep positive d s hpc X₁ i₁ hi₁ hii₁) f fl) :
    longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X₁) i₁ *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i := by
  have hL := longer_lists M xfer roots conj keep positive d s t hpc X i hi hii
  have hL₁ := longer_lists M xfer roots conj keep positive d s t hpc X₁ i₁ hi₁ hii₁
  have hd := hL.2.2.2.1 X₁ i₁ hi₁ hii₁ f hf
  have he : fl = i₁ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) ×
      ((shoreFamily M).Tup s × strType q [true])) (((shoreFamily M).Tup s × strType q [false]) ×
      ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i :=
    isLiftOf_unique hpc hfl hd.1
  have hF := hd.2
  rw [← he] at hF
  refine commutesPass_of_passLeftAct ((shoreFamily M).frameMul t) ((shoreFamily M).frame_mul_unit t) _ _ fl
    fun a => ?_
  have h1 := (hF.1 (tailVec (shoreFamily M) s t (Pi.single a 1))).1
  rw [hL.1.2.1, hL₁.1.2.1] at h1
  exact h1

/-- **Lemma 15.57, the passages of the coarse codes through the bundles are natural for the lifted maps**: for a map
`f : X → X₁` of `𝔉₀` between objects of grade zero at the place of `𝒪`, with its lift `f̲` over `𝒪`, and each code `b`,
`τ_b(X₁) (1 ⊗ f̲) = (f̲ ⊗ 1) τ_b(X)`. -/
theorem bundleTau_natural {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    (X X₁ : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L L₁ : Type} [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₁ : Matrix (X₁.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₁.pass []))
    {f : Matrix X₁.Xo X.Xo ℂ} (hf : F0Map X X₁ f) (fl : Matrix L₁ L ℂ)
    (hfl : IsLiftOf (bundleLift M xfer roots conj keep positive d hpc X i hi hii)
      (bundleLift M xfer roots conj keep positive d hpc X₁ i₁ hi₁ hii₁) f fl) (b : Bool) :
    bundleTau M xfer roots conj keep positive d hpc X₁ i₁ b *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        bundleTau M xfer roots conj keep positive d hpc X i b :=
  longTau_natural M xfer roots conj keep positive d (n := 0) (Pt := 0) bundleSort ![b] hpc X X₁ i hi hii i₁ hi₁ hii₁
    hf fl hfl

end Longer

end SymPlGH.Paper.Section15Steps
