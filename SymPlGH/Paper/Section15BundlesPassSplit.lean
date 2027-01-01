module

public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAppend
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15StepsLiftsSecondWayCopy

/-!
# Lemma 15.17(b), Step 6: the passage of a bundle through the doubled wire, and the lift cut at the junction

* `bundleAppendPass_split`: the passage `c = R̲_{X, Vᵛ V}` of a bundle through the doubled wire is
  `(1 ⊗ R̲_{X,V}) (R̲_{X,Vᵛ} ⊗ 1)`, entrywise; `bundleAppendPass_split_throughTwo`, the same as matrices.
* `liftPastDual_passDual_cut`: the lift carried back past `Vᵛ` by `R̲_{X,Vᵛ}^*` and then carried past `Vᵛ` and cut at
  the place is `ψ R_{X,Vᵛ}^*` on `(𝒪 ⊗ Vᵛ) ⊗_𝒪 X^♮`: the lift standing at the junction of `Vᵛ V`, cut at the place.
* `liftPastLegInv_pass_cut`: on the other side, `φ^*` after the passage `R̲_{X,V}` is `φ^* R_{X,V}` on
  `X^♮ ⊗_𝒪 (𝒪 ⊗ V)`.

Paper: Lemma 15.17(b), Step 6 (the trace over one leg); Lemmas 15.57, 15.68.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The passage of a bundle through the doubled wire splits** (Lemmas 15.57, 15.68): `c = R̲_{X, Vᵛ V}` is
`(1 ⊗ R̲_{X,V}) (R̲_{X,Vᵛ} ⊗ 1)`,
`c((v₁, v₂), l'; l, (w₁, w₂)) = Σ_m R̲_{X,Vᵛ}(v₁, m; l, w₁) R̲_{X,V}(v₂, l'; m, w₂)`. -/
theorem bundleAppendPass_split (v₁ v₂ w₁ w₂ : Fin q) (l' l : B.L) :
    bundlePassB M xfer roots conj keep positive d B [false, true] ((v₁, (v₂, ())), l') (l, (w₁, (w₂, ()))) =
      ∑ m, bundlePassB M xfer roots conj keep positive d B [false] ((v₁, ()), m) (l, (w₁, ())) *
        bundlePassB M xfer roots conj keep positive d B [true] ((v₂, ()), l') (m, (w₂, ())) := by
  refine (congrFun (congrFun (bundlePassB_append M xfer roots conj keep positive d B [false] [true])
    ((v₁, (v₂, ())), l')) (l, (w₁, (w₂, ())))).trans ?_
  rw [bundleAppendPass_apply]
  rfl

/-- **The passage of a bundle through the doubled wire splits**, as matrices: `R̲_{X, Vᵛ V}` is the passage through
`Vᵛ` and then through `V`, read on `Vᵛ V = Vᵛ ⊗ V`. -/
theorem bundleAppendPass_split_throughTwo :
    bundlePassB M xfer roots conj keep positive d B [false, true] =
      (throughTwo (bundlePassB M xfer roots conj keep positive d B [false])
        (bundlePassB M xfer roots conj keep positive d B [true])).submatrix
        (fun p => (strAppendEquiv [false] [true] p.1, p.2)) (fun p => (p.1, strAppendEquiv [false] [true] p.2)) := by
  exact (bundlePassB_append M xfer roots conj keep positive d B [false] [true]).trans
    (bundleAppendPass_eq_throughTwo B.base [false] [true])

end Bundle

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- The passage of a lift is a partial isometry: `R (R^* R) = R`. -/
theorem liftPass_mul_gram (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T : List Bool) :
    Y.R T * ((Y.R T)ᴴ * Y.R T) = Y.R T := by
  have hM := shoreFamily_mixedLiteral (M := M)
  refine mul_gram_of_idem _ ?_
  rw [← bundle_freeR_range hM Y T, Matrix.mul_assoc, ← Matrix.mul_assoc _ (freeR _ _),
    bundle_freeR_iso hM Y T, Matrix.one_mul]

/-- **The lift carried back past `Vᵛ` and then past `Vᵛ` again, cut at the place, is cut at the junction**
(Lemma 15.17(b), Step 6): `ψ̃ R̲_{X,Vᵛ}^* = ψ R_{X,Vᵛ}^*` on `(𝒪 ⊗ Vᵛ) ⊗_𝒪 X^♮`, read on `Vᵛ ⊗ X̲`. -/
theorem liftPastDual_passDual_cut (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    liftPastDual Y * (bundlePass Y [false])ᴴ =
      Y.Λ.ψ * (Y.R [false])ᴴ * freeL ((shoreKindCharts M).strCarrier [false]) Y.Λ.bim.l := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hg := congrArg Matrix.conjTranspose (liftPass_mul_gram Y [false])
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hg
  unfold liftPastDual bundlePass
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (freeR _ _), ← Matrix.mul_assoc (freeR _ _ * _), bundle_freeR_range hM Y [false], hg,
    ← Matrix.mul_assoc]

/-- **On the other side, the lift carried past `V` and back by `φ^*` is cut at the junction** (Lemma 15.17(b),
Step 6): `φ^* freeL R̲_{X,V} = φ^* R_{X,V}` on `X^♮ ⊗_𝒪 (𝒪 ⊗ V)`, read on `X̲ ⊗ V`. -/
theorem liftPastLegInv_pass_cut (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Y.Λ.φᴴ * freeL ((shoreKindCharts M).strCarrier [true]) Y.Λ.bim.l * bundlePass Y [true] =
      Y.Λ.φᴴ * Y.R [true] * freeR (strType q [true]) Y.Λ.bim.r := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hg : Y.R [true] * (Y.R [true])ᴴ * Y.R [true] = Y.R [true] := by
    rw [Matrix.mul_assoc]; exact liftPass_mul_gram Y [true]
  unfold bundlePass
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (freeL _ _), ← Matrix.mul_assoc (freeL _ _),
    bundle_freeL_range hM Y [true], hg, Matrix.mul_assoc]

end Lift

end SymPlGH.Paper.Section15Steps
