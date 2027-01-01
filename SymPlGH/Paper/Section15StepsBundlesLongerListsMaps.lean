module

public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15StepsBundlesFineRho
public import SymPlGH.Paper.Section15StepsBundlesFineRhoLonger

/-!
# Section 15.11, Lemma 15.56 (vi): the lifted maps over the longer lists

For objects `X`, `X₂` of grade zero at a place, at the passages of Lemma 15.39, and a map `f` of `𝔉₀` over the longer
lists `𝒩' = 𝒩 ⊗ ℛ` (hence of `𝔉₀` over `𝒩`): the lift of `f` over `𝒩` is `f^♮ = i₂^* (f ⊗ 1) i₁`, and its lift over
`𝒩'` is `f^♮ ⊗ 1` (`longer_maps`).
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

section Maps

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi), the lifted maps**: for a map `f` of `𝔉₀` over the longer lists between objects of grade zero,
the lift of `f` over `𝒩` is `i₂^* (f ⊗ 1) i₁` and its lift over `𝒩' = 𝒩 ⊗ ℛ` is that lift beside the identity of
`ℛ`. -/
theorem longer_maps (hpc : IsPlace M s pc)
    (X X₂ : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    (hk₂' : (GradeZeroRange.longer M d t X₂ (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll)
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (i₁ : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₁ ℂ)
    (hi₁ : i₁ᴴ * i₁ = 1)
    (hii₁ : i₁ * i₁ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i₂ : Matrix (X₂.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L₂ ℂ)
    (hi₂ : i₂ᴴ * i₂ = 1)
    (hii₂ : i₂ * i₂ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X₂.pass []))
    (f : Matrix X₂.Xo X.Xo ℂ)
    (hf : F0Map
      (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
      (GradeZeroRange.longer M d t X₂ (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))) f) :
    IsLiftOf (longerBaseLift M xfer roots conj keep positive d s hpc X i₁ hi₁ hii₁)
        (longerBaseLift M xfer roots conj keep positive d s hpc X₂ i₂ hi₂ hii₂) f
        (i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ∧
      IsLiftOf (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i₁ hi₁ hii₁)
        (longerPlaceLift M xfer roots conj keep positive d s t hpc X₂ hk₂' i₂ hi₂ hii₂) f
        ((i₂ᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i₁) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hf₀ : F0Map X X₂ f := Corner.F0Map.of_longer M xfer roots conj keep positive d t hpc hf
  have hfh := Corner.bothSides_F0Map_pass_natural M xfer roots conj keep positive d hR hC hpc
    (GradeZeroRange.keepsAll xfer conj keep X) hf₀ []
  have hfh' := Corner.bothSides_F0Map_pass_natural M xfer roots conj keep positive d hR hC
    (isPlace_appended M s t hpc) hk' hf []
  have hρ := Corner.objRhoOf_natural M xfer roots conj keep positive d t hpc hk' hf₀
  have hq : (longerPassN M xfer roots conj keep positive d s t hpc X₂)ᴴ *
      ((f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) *
        (longerPassN M xfer roots conj keep positive d s t hpc X)ᴴ := by
    simp only [longerPassN, successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]
    exact successiveCable_natural _ _ _ f hρ
  have uN₁ := longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk'
  have uN₂ := longerPassN_unitary M xfer roots conj keep positive d s t hpc X₂ hk₂'
  refine ⟨?_, ?_⟩
  · exact liftAtOfIso_isLiftOf _ _ i₁ hi₁ hii₁ i₂ hi₂ hii₂ X.pass rfl X₂.pass rfl _
      (longerBaseLift M xfer roots conj keep positive d s hpc X i₁ hi₁ hii₁).isPass _
      (longerBaseLift M xfer roots conj keep positive d s hpc X₂ i₂ hi₂ hii₂).isPass hfh
  · exact longLift_isLiftOf _ _ _ _ uN₁.1 uN₂.1 i₁ hi₁ hii₁ i₂ hi₂ hii₂
      (longer_core M xfer roots conj keep positive d s t _ hpc X hk')
      (longer_core M xfer roots conj keep positive d s t _ hpc X₂ hk₂') _ rfl _ rfl _
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i₁ hi₁ hii₁).isPass _
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X₂ hk₂' i₂ hi₂ hii₂).isPass f hfh' hq

end Maps

end SymPlGH.Paper.Section15Steps
