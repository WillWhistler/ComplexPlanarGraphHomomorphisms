module

public import SymPlGH.Paper.Section15StepsBundlesThreeYBAlgebra
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly

/-!
# Section 15.11, Lemma 15.57: three bundles satisfy the Yang–Baxter relation

The passages `R̲_{X,Y}` of the bundles satisfy the Yang–Baxter relation among themselves. Read through `z = c ρ_Z`, the
realisation of the third bundle followed by the passage of the list wire through its string `T_Z`, the passages
`R̲_{X,Z}` and `R̲_{Y,Z}` are the passages of `X̲` and `Y̲` through `T_Z` followed by the inverse passages of the coarse
numbers (`bundleCross_compress_tau`). So the relation for `X̲`, `Y̲`, `Z̲` follows from that of `X̲`, `Y̲` with the string
`T_Z` (15.liftyb, `bundle_yb`), that of `X̲`, `Y̲` with the coarse numbers (`bundleCross_coarse_yb`), and
`z^* z = ν_Z 1` (Lemma 15.46).

* `bundleRealPass_gram`: `z^* z = ν_Z 1`;
* `bundle_yb_three`: **Lemma 15.57, the Yang–Baxter relation of three bundles**.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' B'' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **`z^* z = ν_Z 1`**: the realisation of the bundle has `ρ_Z^* ρ_Z = ν_Z 1` (Lemma 15.46), and the passage of the
list wire through the string is unitary. -/
theorem bundleRealPass_gram :
    (bundleRealPass M xfer roots conj keep positive d B'')ᴴ * bundleRealPass M xfer roots conj keep positive d B'' =
      ((placeScale pair B''.X.word : ℝ) : ℂ) • 1 := by
  have hρ := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B''.X B''.i B''.hi B''.hii).1
  have hu := CodeFamily.cablePass_unitary
    (fun i => ((shoreKindCharts M).strCarrier (realPow (wordLen B''.X.word))).pass (bundleSort i))
    (fun i => ((shoreKindCharts M).strCarrier (realPow (wordLen B''.X.word))).magic (bundleSort i))
  unfold bundleRealPass
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen B''.X.word))) bundleSort)ᴴ]
  have e : ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen B''.X.word))) bundleSort)ᴴ *
      (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen B''.X.word))) bundleSort = 1 :=
    hu.2
  rw [e, Matrix.one_mul]
  exact hρ.2.1

/-- **Lemma 15.57, the Yang–Baxter relation of three bundles**: for bundles `X̲`, `Y̲`, `Z̲`,
`(R̲_{Y,Z} ⊗ 1)(1 ⊗ R̲_{X,Z})(R̲_{X,Y} ⊗ 1) = (1 ⊗ R̲_{X,Y})(R̲_{X,Z} ⊗ 1)(1 ⊗ R̲_{Y,Z})`. -/
theorem bundle_yb_three (lxfer : LocalToFine D period M.X hl hr) :
    (bundleCross M xfer roots conj keep positive d B' B'' ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc B''.L B'.L B.L).symm (Equiv.prodAssoc B'.L B''.L B.L).symm *
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B B'') *
      (bundleCross M xfer roots conj keep positive d B B' ⊗ₖ (1 : Matrix B''.L B''.L ℂ)).submatrix
        (Equiv.prodAssoc B'.L B.L B''.L).symm (Equiv.prodAssoc B.L B'.L B''.L).symm =
    ((1 : Matrix B''.L B''.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B B') *
      (bundleCross M xfer roots conj keep positive d B B'' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
        (Equiv.prodAssoc B''.L B.L B'.L).symm (Equiv.prodAssoc B.L B''.L B'.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B' B'') := by
  have hτX := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  have hτY := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B'.X B'.hk B'.i B'.hi B'.hii
  have hν : ((placeScale pair B''.X.word : ℝ) : ℂ) ≠ 0 := by
    have h0 := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B''.X B''.i B''.hi
      B''.hii).1.1
    exact_mod_cast ne_of_gt h0
  exact yb_of_compressions _ _ _ _ _ _ _ _ _
    (bundleCross_compress_tau M xfer roots conj keep positive d B B'' lxfer)
    (bundleCross_compress_tau M xfer roots conj keep positive d B' B'' lxfer)
    (bundle_yb M xfer roots conj keep positive d B B' lxfer (realPow (wordLen B''.X.word)))
    (bundleCross_coarse_yb M xfer roots conj keep positive d B B' lxfer bundleSort)
    hτX.2 hτY.2 (bundleRealPass_gram M xfer roots conj keep positive d B'') hν

end SymPlGH.Paper.Section15Steps
