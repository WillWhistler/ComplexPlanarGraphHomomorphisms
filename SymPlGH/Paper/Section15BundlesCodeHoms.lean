module

public import SymPlGH.Paper.Section15BundlesLiftedHoms
public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Paper.Section15PiecesJointLabels

/-!
# Lemma 15.17(a): an action of a bundle read through the lift of a homomorphism of objects

For two bundles with products and units `W`, `W'` and a map `f` of their objects with a lift `f^♮` (rule (L2)), the
laws of `f` on the objects pass to the bundled codes (`bundleCode_hom_mul`, `bundleCode_hom_unit`,
`bundleCode_hom_frob`): `f m = m' (f ⊗ f)`, `f u = u'` and `u'^* m' (f ⊗ 1) = u^* m (1 ⊗ f^*)` give the same laws for
`f^♮` and the bundled products and units. So a dagger action of `W'` read through `f^♮` is a dagger action of `W`
(`bundleCode_placeAction_through`).

Paper: Lemma 15.17(a); Lemma 15.67; (CA5).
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
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {M xfer roots conj keep positive d hpc}
  {W W' : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc}
  {f : Matrix W'.B.X.Xo W.B.X.Xo ℂ} {fl : Matrix W'.code.H W.code.H ℂ}

/-- The column of the lifted unit vector of the unit object. -/
abbrev unitLiftCol : Matrix (unitBundle M xfer roots conj keep positive d hpc).L Unit ℂ :=
  Matrix.of fun l _ => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => (1 : ℂ)) l


theorem code_eta_eq (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) : W.code.η = W.fl * unitLiftCol := by
  ext x u
  simp only [BundleWithProduct.code, bundleUnitVec, unitLiftCol, Matrix.of_apply, Matrix.mul_apply,
    ← Matrix.mulVec_mulVec]
  rfl

/-- **The lift of a homomorphism carries the bundled product to the bundled product.** -/
theorem bundleCode_hom_mul (hfl : IsLiftOf W.B.base W'.B.base f fl) (h : f * W.m = W'.m * (f ⊗ₖ f)) :
    fl * W.code.m = W'.code.m * (fl ⊗ₖ fl) :=
  liftedHom_mul hpc W.hU W.hml W'.hU W'.hml hfl h

/-- **The lift of a homomorphism carries the bundled unit to the bundled unit.** -/
theorem bundleCode_hom_unit (hfl : IsLiftOf W.B.base W'.B.base f fl) (h : f * W.u = W'.u) :
    fl * W.code.η = W'.code.η := by
  rw [code_eta_eq, code_eta_eq, ← Matrix.mul_assoc, liftedHom_unit hpc W.hfl W'.hfl hfl h]

/-- **The lift of a homomorphism keeps the Frobenius forms of the bundled codes.** -/
theorem bundleCode_hom_frob (hfl : IsLiftOf W.B.base W'.B.base f fl)
    (h : W'.uᴴ * W'.m * (f ⊗ₖ (1 : Matrix W'.B.X.Xo W'.B.X.Xo ℂ)) =
      W.uᴴ * W.m * ((1 : Matrix W.B.X.Xo W.B.X.Xo ℂ) ⊗ₖ fᴴ)) :
    W'.code.ηᴴ * W'.code.m * (fl ⊗ₖ (1 : Matrix W'.code.H W'.code.H ℂ)) =
      W.code.ηᴴ * W.code.m * ((1 : Matrix W.code.H W.code.H ℂ) ⊗ₖ flᴴ) := by
  obtain ⟨V, hV⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d W.B W'.B
  have k := liftedHom_frob hpc W.hU W.hml W'.hU W'.hml hV W.hfl W'.hfl hfl h
  rw [code_eta_eq, code_eta_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [BundleWithProduct.code, bundleProductMap, Matrix.mul_assoc] at k ⊢
  exact congrArg (fun Z => unitLiftColᴴ * Z) k

/-- **A dagger action of a bundle read through the lift of a homomorphism of objects is a dagger action** of the
other bundle (Lemma 15.17(a), (CA5)). -/
theorem bundleCode_placeAction_through {Y : Type} [Fintype Y] [DecidableEq Y] {ρ' : Matrix Y (W'.code.H × Y) ℂ}
    (hρ' : W'.code.PlaceAction ρ') (hfl : IsLiftOf W.B.base W'.B.base f fl) (hm : f * W.m = W'.m * (f ⊗ₖ f))
    (hu : f * W.u = W'.u)
    (hfrob : W'.uᴴ * W'.m * (f ⊗ₖ (1 : Matrix W'.B.X.Xo W'.B.X.Xo ℂ)) =
      W.uᴴ * W.m * ((1 : Matrix W.B.X.Xo W.B.X.Xo ℂ) ⊗ₖ fᴴ)) :
    W.code.PlaceAction (actionThrough (K := W.code) (K' := W'.code) fl ρ') :=
  placeAction_through_frob hρ' (bundleCode_hom_mul hfl hm) (bundleCode_hom_unit hfl hu)
    (bundleCode_hom_frob hfl hfrob)

end SymPlGH.Paper.Section15Steps
