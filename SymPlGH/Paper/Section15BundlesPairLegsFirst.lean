module

public import SymPlGH.Paper.Section15BundlesPairLegsCompress
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised

/-!
# Section 15.11, Lemma 15.57: the bundle passes the coarse numbers and a string of legs, through the lift at the first
numbers

For a bundle `X̲` with its lift `X^♮_1` at the first numbers of `𝒪 ⊗ 𝒪` (`BundleData.first`), a string `T` of legs,
`c : 𝒪 ⊗ T → T ⊗ 𝒪` the passage of the list wire through `T`, `τ_X : X̲ ⊗ 𝒪 → 𝒪 ⊗ X̲` the passage of the coarse
numbers through the bundle and `R̲_{X,T}` its passage through `T`: with `I = 𝟙 ⊗ ·` the insertion of the bundle at the
first numbers and `D = 𝟙 ⊗ ·` the insertion of `𝒪 ⊗ T` at the second numbers (`pairLegsIns`), the passage of the lift
through `(𝒪 ⊗ 𝒪) ⊗ T` compressed by `I ⊗ D` and `D ⊗ I` is

  `(D ⊗ I)^* R_{X_1,T} (I ⊗ D) = ((1 ⊗ τ_X)(c ⊗ 1))^* (R̲_{X,T} ⊗ 1)(1 ⊗ c)`

(`bundleFirst_compress_pairLegs`): the bundle passes the coarse numbers and then the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **`D = 𝟙 ⊗ ·`: `𝒪 ⊗ T` at the second numbers of `(𝒪 ⊗ 𝒪) ⊗ T`, with the unit at the first.** -/
abbrev pairLegsIns (T : List Bool) :
    Matrix ((shoreFamily M).Tup bundleSort4 × strType q T) ((shoreFamily M).Tup bundleSort × strType q T) ℂ :=
  renumW (blockBraid (shoreFamily M) bundleSort bundleSort) (strType q T) *
    (longOut (shoreFamily M) bundleSort bundleSort ((shoreKindCharts M).strCarrier T))ᴴ *
    pairOnesIns (F := shoreFamily M) bundleSort ((shoreFamily M).Tup bundleSort × strType q T)

/-- **The passage of the lift at the first numbers through `(𝒪 ⊗ 𝒪) ⊗ T`, compressed by the insertions**
(Lemma 15.57): `(D ⊗ I)^* R_{X_1,T} (I ⊗ D) = ((1 ⊗ τ_X)(c ⊗ 1))^* (R̲_{X,T} ⊗ 1)(1 ⊗ c)`. -/
theorem bundleFirst_compress_pairLegs (T : List Bool) :
    (pairLegsIns M T ⊗ₖ (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L))ᴴ * B.first.R T *
        ((show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) ⊗ₖ pairLegsIns M T) =
      (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleTauPair M xfer roots conj keep positive d B) *
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort ⊗ₖ
          (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup bundleSort) B.L).symm id)ᴴ *
      ((bundlePassB M xfer roots conj keep positive d B T ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)).submatrix
          (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup bundleSort)).symm
          (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup bundleSort)).symm *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hm : ∀ z x y : (shoreFamily M).Tup bundleSort, (shoreFamily M).frameMul bundleSort z (x, y) =
      if x = z ∧ y = z then 1 else 0 := fun z x y => frameMul_bundleSort hM z x y
  obtain ⟨hrt, hlt, -, -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  have hkey := bundleFirst_key_of (B := B) T (bundleFirst_pass_free M xfer roots conj keep positive d B T)
  have hw := tail_free_decomposition (F := shoreFamily M) bundleSort hm ((shoreKindCharts M).strCarrier T)
  simp only [Matrix.mul_assoc] at hw
  have S := passage_compress_free bundleSort4 ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.isRightActionOf
    B.first.Λ.bim.isLeftActionOf B.first.Λ.bim.comm (B.first.R T) (B.first.isPass T).1 (B.first.isPass T).2.1
    (B.first.isPass T).2.2.2.1 (pairOnesIns bundleSort B.L) (bundlePass B.base T) hkey
    (fun b => tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1))
    (fun b => (pointInsR (F := shoreFamily M) bundleSort (strType q T) b)ᴴ *
      (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort) (pairLegsIns M T)
    (by rw [pairLegsIns]; simp only [Matrix.mul_assoc]; exact hw)
  have hl1 : ∀ b, B.first.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) b := fun b => by
    rw [hlt]; exact passLeftAct_pairOnesIns bundleSort _ b
  have hr1 : ∀ b, B.first.Λ.bim.r (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) *
      (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns bundleSort B.L) =
      Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0 :=
    fun b => by rw [hrt]; exact listRight_pairOnesIns bundleSort b
  simp only [hl1, hr1] at S
  rw [S, sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, sum_rcol_pass (F := shoreFamily M) bundleSort]

end SymPlGH.Paper.Section15Steps
