module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartFront
public import SymPlGH.Paper.Section15StepsBundlesPairCross

/-!
# Section 15.11, Lemma 15.59 at the front place: the part of the bundle is the lift over the longer lists, as a
# bimodule

For a bundle `X̲` (the lift of an object of grade zero over `𝒪` on the range of `i`) and the list algebra `𝒩 = 𝒪 ⊗ ℛ`
with further numbers on the kinds `t`, the part `Θ(𝒩 ⊗ X̲)` of the bundle at the place of `𝒪` is the lift `X^♮` of the
object over `𝒩` at that place (Lemma 15.56, `longerPlaceLift`), as a bimodule over `𝒩`: the isometry
`W = Γ^* (w ⊗ 1)` from the space `X̲ ⊗ ℛ` of the lift onto the part carries the two actions of `𝒩` on the lift to those
on `𝒩 ⊗ X̲`, the right action passing the bundle by the coarse passages (proof of Lemma 15.59).

* `bundleBaseW_hom`, `bundleBaseW_right`: `w` is natural for the codes and carries the right action of `𝒪`;
* `frontLift`: the lift over `𝒪 ⊗ ℛ` at the place of `𝒪`;
* `frontPart_bimodule`: the identification of the part with the lift, as bimodules.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Paper.Section15 (tupCarrier)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- The carrier of the codes on the bundle (`liftCarrier`). -/
abbrev partCarrier : (shoreFamily M).Carrier B.L :=
  liftCarrier M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii

/-- The bundle as a bimodule over `𝒪`, on `B.L`. -/
abbrev partBim : BimoduleWire ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) B.L :=
  B.base.Λ.bim

/-- **`w` is natural for the codes**, on the bundle. -/
theorem bundleBaseW_hom :
    CodeFamily.Carrier.Hom (partCarrier M xfer roots conj keep positive d B)
      ((tupCarrier (shoreFamily M) bundleSort).tensor (partCarrier M xfer roots conj keep positive d B))
      (baseW (partBim M xfer roots conj keep positive d B).l) := by
  obtain ⟨hν, hg, hact, -⟩ := Corner.placeRealisation_of M xfer roots conj keep positive d (n := 0) bundleSort hpc
    (longerBaseLift M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii)
  exact baseW_hom_of_real (shoreFamily_mixedLiteral (M := M)) (fun e => (hact e).1)
    (liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii)
    (Complex.ofReal_ne_zero.mpr hν.ne') hg

/-- **`w` carries the right action of `𝒪` on the bundle to that on `𝒪 ⊗ X̲`**, through the coarse passages. -/
theorem bundleBaseW_right (e : (shoreFamily M).Tup bundleSort → ℂ) :
    baseW (partBim M xfer roots conj keep positive d B).l * (partBim M xfer roots conj keep positive d B).r e =
      adjRight (shoreFamily M) bundleSort (partCarrier M xfer roots conj keep positive d B) e * baseW (partBim M xfer roots conj keep positive d B).l := by
  obtain ⟨hν, hg, hact, -⟩ := Corner.placeRealisation_of M xfer roots conj keep positive d (n := 0) bundleSort hpc
    (longerBaseLift M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii)
  exact baseW_right_of_real (shoreFamily_mixedLiteral (M := M)) (fun e => (hact e).1) (fun e => (hact e).2)
    (liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii)
    (Complex.ofReal_ne_zero.mpr hν.ne') hg e

variable {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

/-- **The lift of the object over `𝒪 ⊗ ℛ` at the place of `𝒪`** (Lemma 15.56), on `X̲ ⊗ ℛ`. -/
abbrev frontLift :=
  longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii

/-- The lift over `𝒪 ⊗ ℛ` as a bimodule, on `X̲ ⊗ ℛ`. -/
abbrev frontBim : BimoduleWire ((shoreFamily M).frameMul (CodeFamily.appendSort t bundleSort))
    ((shoreFamily M).frameUnit (CodeFamily.appendSort t bundleSort)) (B.L × (shoreFamily M).Tup t) :=
  (frontLift M xfer roots conj keep positive d B t).Λ.bim

/-- **`W` for the bundle.** -/
abbrev partW := frontW t (partBim M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B)

/-- **Lemma 15.59 at the place of `𝒪` in `𝒪 ⊗ ℛ`, the bimodule**: the part `Θ(𝒩 ⊗ X̲)` of the bundle at the place is the
lift `X^♮` over `𝒩 = 𝒪 ⊗ ℛ`, as a bimodule: `W` is an isometry with range `Θ`, and it carries the left and right
actions of `𝒩` on the lift to those on `𝒩 ⊗ X̲`. -/
theorem frontPart_bimodule :
    (partW M xfer roots conj keep positive d B t)ᴴ * partW M xfer roots conj keep positive d B t = 1 ∧
      partW M xfer roots conj keep positive d B t * (partW M xfer roots conj keep positive d B t)ᴴ =
        bundleTheta (CodeFamily.appendSort t bundleSort) (longPos (P := Pt + 1) (0 : Fin 2))
          (longPos (P := Pt + 1) (1 : Fin 2)) (frontSort_zero t) (frontSort_one t) (partBim M xfer roots conj keep positive d B) ∧
      (∀ η, partW M xfer roots conj keep positive d B t * (frontBim M xfer roots conj keep positive d B t).l η =
        adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort t bundleSort) η *
          partW M xfer roots conj keep positive d B t) ∧
      (∀ η, partW M xfer roots conj keep positive d B t * (frontBim M xfer roots conj keep positive d B t).r η =
        adjRight (shoreFamily M) (CodeFamily.appendSort t bundleSort) (partCarrier M xfer roots conj keep positive d B) η *
          partW M xfer roots conj keep positive d B t) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hrt, hlt, hla, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort t hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii
  have hτ := longTau_eq_framePassage M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii t
  refine ⟨frontW_iso hM t _ _, frontW_range hM t _ _ (bundleBaseW_hom M xfer roots conj keep positive d B),
    fun η => ?_, fun η => ?_⟩
  · refine frontW_left hM t _ _ (bundleBaseW_hom M xfer roots conj keep positive d B) _
      (frontBim M xfer roots conj keep positive d B t).isLeftActionOf hla (fun e => ?_) η
    rw [hlt e, hτ]
  · exact frontW_right t _ _ (bundleBaseW_right M xfer roots conj keep positive d B) _
      (frontBim M xfer roots conj keep positive d B t).isRightActionOf hra hrt η

end SymPlGH.Paper.Section15Steps
