module

public import SymPlGH.Paper.Section15BundlesLabelsActString

/-!
# Lemma 15.68: the lift of `J` carried past `Vᵛ` is natural for the coarse codes

Lemma 15.68 ((5d)), Lemmas 15.56, 15.57.

The map `(1 ⊗ ι) ψ_J (ρ^* ⊗ 1) : (𝒪 ⊗ T_J) ⊗ (𝒪 ⊗ Vᵛ) → (𝒪 ⊗ Vᵛ) ⊗ W` is a map of carriers for the coarse codes:
`ρ^*` is the adjoint of a map of carriers (Lemma 15.57), `ψ_J` is natural from the bundle beside `𝒪 ⊗ Vᵛ` to
`𝒪 ⊗ Vᵛ` beside the object, and the inclusion `ι` of the object into its string `W` is natural, since the passages of
the codes through `W` keep its range.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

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

/-- **The lift of `J` (`b = true`) or `J′` (`b = false`) carried past `Vᵛ`, read on the realisation and in the string
`W`, is a map of carriers for the coarse codes** (Lemma 15.68): `(1 ⊗ ι) ψ_J (ρ^* ⊗ 1)` from `(𝒪 ⊗ T_J) ⊗ (𝒪 ⊗ Vᵛ)`
to `(𝒪 ⊗ Vᵛ) ⊗ W`. -/
theorem pairPsiZ_hom (hpc : IsPlace M bundleSort pc) (b : Bool) :
    CodeFamily.Carrier.Hom ((legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b)).tensor (legStrCar M [false]))
      ((legStrCar M [false]).tensor (wordCarrier M d (pairWord b))) (pairPsiZ M xfer roots conj keep positive d hpc b) := by
  refine hom_of_commutesPass M fun c => ?_
  set BB := pairLoopsBundle M xfer roots conj keep positive d hpc b
  have hρ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d BB)
      (legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b))
      (pairReal M xfer roots conj keep positive d hpc b) :=
    liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc BB.X BB.i BB.hi BB.hii
  have a1 : CommutesPass (successiveCarrierPassage ((legStrCar M (pairRealStr M xfer roots conj keep positive d hpc b)).pass c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
        ((legHCarrier M bundleSort).pass c))
      ((pairReal M xfer roots conj keep positive d hpc b)ᴴ ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
          ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ)) :=
    (commutesPass_of_hom M hρ.adjoint c).passKron (CommutesPass.passOne (cX := (legHCarrier M bundleSort).pass c))
  have a2 := psi_code M xfer roots conj keep positive d BB c
  have hX : CommutesPass (objCodePass M xfer roots conj keep positive d BB c) ((wordCarrier M d (pairWord b)).pass c)
      (pairInclW M xfer roots conj keep positive d hpc b) :=
    commutesPass_dispCompress _ _ BB.X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc BB.X c)
  have a3 : CommutesPass (successiveCarrierPassage ((legHCarrier M bundleSort).pass c)
        (objCodePass M xfer roots conj keep positive d BB c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) ((wordCarrier M d (pairWord b)).pass c))
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
          ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ) ⊗ₖ
        pairInclW M xfer roots conj keep positive d hpc b) :=
    (CommutesPass.passOne (cX := (legHCarrier M bundleSort).pass c)).passKron hX
  have h := a1.passComp (a2.passComp a3)
  unfold pairPsiZ pairPsiZ0
  rw [← Matrix.mul_assoc]
  exact h

end SymPlGH.Paper.Section15Steps
