module

public import SymPlGH.Paper.Section15StepsBundlesProductCross
public import SymPlGH.Paper.Section15Lemma1572WholeListBundleSlots

/-!
# Lemma 15.68: the passage of a bundle through a juxtaposition of strings is a successive passage

By Lemma 15.57 the bundle passes `T T'` as `(1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`; read on `T ⊗ T'` this is the passage of
the bundle through `T` and then through `T'` (naturality in Lemma 15.68).

* `bundleAppendPass_eq_throughTwo`: `(1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)` is the passage through `T` and then `T'`.
* `passageBlock_bundlePassB_append`: the blocks of the passage of the bundle through `T T'`.

Paper: Lemmas 15.57, 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **`(1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)` is the passage of the bundle through `T` and then through `T'`**, read on
`T T' = T ⊗ T'` (Lemmas 15.57, 15.68). -/
theorem bundleAppendPass_eq_throughTwo (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (T T' : List Bool) :
    bundleAppendPass Y T T' = (throughTwo (bundlePass Y T) (bundlePass Y T')).submatrix
      (fun p => (strAppendEquiv T T' p.1, p.2)) (fun p => (p.1, strAppendEquiv T T' p.2)) := by
  ext ⟨r, l'⟩ ⟨l, u⟩
  rw [bundleAppendPass_apply]
  simp only [throughTwo, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Lift

section Bundle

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

/-- **The blocks of the passage of the bundle through `T T'`** are those of its passage through `T` and then through
`T'` (Lemmas 15.57, 15.68). -/
theorem passageBlock_bundlePassB_append
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T T' : List Bool) (a c : B.L) :
    passageBlock (bundlePassB M xfer roots conj keep positive d B (T ++ T')) a c =
      (passageBlock (throughTwo (bundlePassB M xfer roots conj keep positive d B T)
        (bundlePassB M xfer roots conj keep positive d B T')) a c).submatrix
        (strAppendEquiv T T') (strAppendEquiv T T') := by
  rw [bundlePassB_append M xfer roots conj keep positive d B T T', bundleAppendPass_eq_throughTwo]
  ext r u
  rfl

end Bundle

end SymPlGH.Paper.Section15Steps
