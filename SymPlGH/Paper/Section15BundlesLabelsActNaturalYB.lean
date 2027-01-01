module

public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAlgebra
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly
public import SymPlGH.Paper.Section15StepsBothSidesListPass

/-!
# Lemma 15.68: the passage of a bundle through a string, carried past the two coarse numbers

Lemma 15.68 ((5d) the labels act on the doubled wire), Lemma 15.57.

With `τ_X : 𝒪 ⊗ X̲ → X̲ ⊗ 𝒪` the passage of the two coarse numbers through the bundle and `c` their passage through the
string `T`, the passage `R̲_{X,T}` of the bundle through the string satisfies
`H_T (1 ⊗ c) = (c ⊗ 1) H'_T`, `H_T = (1 ⊗ τ_X^*)(R̲_{X,T} ⊗ 1)`, `H'_T = (1 ⊗ R̲_{X,T})(τ_X^* ⊗ 1)`
(`bundlePass_tau_yb`): `R̲_{X,T}` is a map of carriers (Lemma 15.57), so it carries the cable of the coarse numbers.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section TensorCable

variable {F : CodeFamily Bool} {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
  {Pt : ℕ} (t : Fin Pt → Bool)

/-- **The cable through `P ⊗ Q`** is `(1 ⊗ c_Q)(c_P ⊗ 1)`, in the form of the Yang–Baxter relation. -/
theorem framePassage_tensor_ybM (P : F.Carrier U) (Q : F.Carrier Y) :
    F.framePassage (P.tensor Q) t = ybM2 (U := U) (F.framePassage Q t) * ybM1 (F.framePassage P t) := by
  rw [framePassage_tensor_eq]
  rfl

/-- **The cable through `Q ⊗ P`** is `(1 ⊗ c_P)(c_Q ⊗ 1)`, in the form of the Yang–Baxter relation. -/
theorem framePassage_tensor_ybN (P : F.Carrier U) (Q : F.Carrier Y) :
    F.framePassage (Q.tensor P) t = ybN3 (F.framePassage P t) * ybN2 (U := U) (F.framePassage Q t) := by
  rw [framePassage_tensor_eq]
  ext ⟨⟨y, u⟩, A⟩ ⟨C, ⟨y', u'⟩⟩
  simp only [ybN3, ybN2, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply]

end TensorCable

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

/-- **Lemma 15.68, the passage of a bundle through a string past the two coarse numbers**: with `τ_X` the passage of
the two coarse numbers through the bundle and `c` their passage through the string `T`,
`H_T (1 ⊗ c) = (c ⊗ 1) H'_T`, `H_T = (1 ⊗ τ_X^*)(R̲_{X,T} ⊗ 1)`, `H'_T = (1 ⊗ R̲_{X,T})(τ_X^* ⊗ 1)`. -/
theorem bundlePass_tau_yb (T : List Bool) :
    throughTwo (bundlePassB M xfer roots conj keep positive d B T)
        (bundleTauPair M xfer roots conj keep positive d B)ᴴ *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ
        (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort) =
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort ⊗ₖ
        (1 : Matrix B.L B.L ℂ)) *
      throughTwo (bundleTauPair M xfer roots conj keep positive d B)ᴴ
        (bundlePassB M xfer roots conj keep positive d B T) := by
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  have hu := framePassage_unitary (shoreFamily M) bundleSort
    (bundleCodeCarrier M xfer roots conj keep positive d B)
  rw [← hτ] at hu
  refine yb_tauAdj _ _ _ hu.1 hu.2 ?_
  have h := framePassage_natural_of_hom (bundlePass_hom M xfer roots conj keep positive d B T) bundleSort
  rw [framePassage_tensor_ybM, framePassage_tensor_ybN, ← hτ] at h
  exact h

end SymPlGH.Paper.Section15Steps
