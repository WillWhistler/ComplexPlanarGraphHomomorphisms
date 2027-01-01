module

public import SymPlGH.Paper.Section15BundlesLabelsActNatural

/-!
# Lemma 15.17(a), `J′`: an action read on the realisation of a bundle commutes with the passages of the bundles

The naturality of the action `υ_J` of Lemma 15.68 for the passages of the bundles uses only that the action is a map
of strings `f` read on the realisation of the bundle of `J`, whose adjoint is respected by the lift at the first
numbers (the anchor rule (L5) over the lists of the family). The same holds for any bundle `X̲'` acting on any string
of legs `T₀` (`bundleAct_natural_of_string`); the action of the bundle of `J′` on `V Vᵛ` (Lemma 15.17(a), `J′`) is the
case `T₀ = V Vᵛ`.

Paper: Lemma 15.17(a); Lemma 15.43 ((L1), (L5)); Lemmas 15.56, 15.57, 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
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

set_option maxHeartbeats 1600000 in
/-- **An action read on the realisation of a bundle commutes with the passages of every bundle** (Lemma 15.68, for
any string of legs `T₀`): if the action `υ` of the bundle `X̲'` on `T₀` is `(𝟙^* ⊗ 1) f ε (ρ ⊗ (𝟙 ⊗ ·))` for a map of
strings `f` whose adjoint, read at the second numbers, is respected by the lift of `X̲` at the first numbers, then `υ`
is natural for the passage `R̲_{X,T₀}` and the line `R̲_{X,X'}`. -/
theorem bundleAct_natural_of_string (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T₀ : List Bool)
    (f : Matrix ((shoreFamily M).Tup bundleSort × strType q T₀)
      ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B'.X.word) ++ T₀)) ℂ)
    (υs : Matrix (strType q T₀) (B'.L × strType q T₀) ℂ)
    (hB3 : ∀ (o i : strType q T₀) (l : B'.L),
      υs o (l, i) = ∑ g, (f * strConcat (shoreKindCharts M) bundleSort (realPow (wordLen B'.X.word)) T₀ *
          (bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q T₀))) (g, o) (l, i))
    (hanch : anchorRule B.first T₀ (realPow (wordLen B'.X.word) ++ T₀)
      (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word) ++ T₀))
        ((shoreKindCharts M).strCarrier T₀) f)ᴴ)
    (hfr : ∀ η, (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word) ++ T₀))
        ((shoreKindCharts M).strCarrier T₀) f)ᴴ * adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier T₀) η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word) ++ T₀)) η *
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word) ++ T₀))
          ((shoreKindCharts M).strCarrier T₀) f)ᴴ) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B T₀)
      (bundleCross M xfer roots conj keep positive d B B') (placeSlice υs) := by
  set cT := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier ((realPow (wordLen B'.X.word)) ++ T₀)) bundleSort with hcT
  set cS := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word))) bundleSort with hcS
  set ζ := cT * strConcat (shoreKindCharts M) bundleSort (realPow (wordLen B'.X.word)) T₀ *
    (cSᴴ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q T₀)) with hζ
  set φ := (stringsFreeCol M f)ᴴ * ζ with hφ
  have hF := bundleCross_compress M xfer roots conj keep positive d B B' lxfer
  have hυ : υs = φ * (bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ
      (1 : Matrix (strType q T₀) (strType q T₀) ℂ)) := by
    have hcSu : cSᴴ * cS = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort (realPow (wordLen B'.X.word))
    have hcTu : cTᴴ * cT = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort ((realPow (wordLen B'.X.word)) ++ T₀)
    have e1 : φ * (bundleRealPass M xfer roots conj keep positive d B' ⊗ₖ
        (1 : Matrix (strType q T₀) (strType q T₀) ℂ)) =
        (unitIns (F := shoreFamily M) bundleSort (strType q T₀))ᴴ * (f *
          strConcat (shoreKindCharts M) bundleSort (realPow (wordLen B'.X.word)) T₀ *
          (bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q T₀))) := by
      rw [hφ, hζ, stringsFreeCol, bundleRealPass]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc cSᴴ, hcSu, Matrix.one_mul,
        ← Matrix.mul_assoc cTᴴ, hcTu, Matrix.one_mul]
    rw [e1]
    ext y ⟨l, y'⟩
    rw [hB3]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, unitIns, Matrix.of_apply, star_ite, star_one, star_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hN : ∀ a c, passageBlock (bundlePassB M xfer roots conj keep positive d B T₀) a c * φ =
      φ * passageBlock (throughTwo (bundleCompressH M xfer roots conj keep positive d B (realPow (wordLen B'.X.word)))
        (bundlePassB M xfer roots conj keep positive d B T₀)) a c := by
    intro a c
    have h1 := blocks_of_intertwine _ _ _
      (bundlePass_adj_free_of_anchor M xfer roots conj keep positive d B lxfer f hanch hfr) a c
    have hz : ζ = (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₀)
        bundleSort)).submatrix (fun p => (strAppendEquiv (realPow (wordLen B'.X.word)) T₀ p.1, p.2)) id :=
      framePassage_concat_besideOf (realPow (wordLen B'.X.word)) T₀
    have h2 := besideOf_bundle_natural M xfer roots conj keep positive d B (realPow (wordLen B'.X.word)) T₀ a c
    rw [hφ, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, hz, h2, ← Matrix.mul_assoc]
  exact passReaderNatural_of_compress_blocks (bundlePassB M xfer roots conj keep positive d B T₀)
    (bundleCross M xfer roots conj keep positive d B B') (bundleRealPass M xfer roots conj keep positive d B')
    (bundleCompressH M xfer roots conj keep positive d B (realPow (wordLen B'.X.word))) φ υs hF hυ hN

end SymPlGH.Paper.Section15Steps
