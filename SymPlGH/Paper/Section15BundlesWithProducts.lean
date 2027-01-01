module

public import SymPlGH.Paper.Section15ConjFineMap
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma

/-!
# Section 15.11, Lemma 15.67: a bundle with a product and a unit

The objects of Lemma 15.67 are bundles `X̲` (Lemma 15.57) whose object `X` carries a product `m : X ⊗ X → X` and a
unit `u` from the unit object, both nonzero multiples of maps of `𝔉₀`, the product unchanged when preceded by the
passage of `X` through itself. With the lifts `m^♮`, `u^♮` and the identification `U` of the lift of `X ⊗ X`
with the product of the lifts over `𝒪` (rule (L2)), the bundle has the product `m̲ = m^♮ U^*` and the unit
`u̲ = a(𝟙)`, `a = u^♮ u_∅` (Lemma 15.58); these are a special dagger Frobenius algebra on the whole bundle.

* `bundleProductMap`, `bundleUnitVec`: `m̲` and `u̲`;
* `BundleWithProduct`: a bundle with its product, its unit, their lifts and the laws of a special dagger Frobenius
  algebra of `m̲`, `u̲`.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The bundled product** `m̲ = m^♮ U^*`. -/
abbrev bundleProductMap (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
    (ml : Matrix B.L (B.juxt B).L ℂ) : Matrix B.L (B.L × B.L) ℂ :=
  ml * Uᴴ

/-- **The bundled unit** `u̲ = a(𝟙)`, `a = u^♮ u_∅ : 𝒪 → X̲`, as a column. -/
abbrev bundleUnitVec (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ) : Matrix B.L Unit ℂ :=
  Matrix.of fun x _ => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) x

variable {M xfer roots conj keep positive d} in
/-- **A bundle with a product and a unit** (Lemma 15.67): a bundle `X̲` whose object carries a product `m` and a unit
`u`, nonzero multiples of maps of `𝔉₀`, the product unchanged when preceded by the passage of the object through
itself, with their lifts, the identification `U` of rule (L2) for `X ⊗ X`, and the laws of a special dagger
Frobenius algebra of the bundled product `m̲ = m^♮ U^*` and unit `u̲` on the whole bundle. -/
structure BundleWithProduct (hpc : IsPlace M bundleSort pc) where
  B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc
  U : Matrix (B.L × B.L) (B.juxt B).L ℂ
  hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U
  m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ
  hm : ∃ c : ℂ, c ≠ 0 ∧ F0MapC (B.juxt B).X B.X (c • m)
  ml : Matrix B.L (B.juxt B).L ℂ
  hml : IsLiftOf (B.juxt B).base B.base m ml
  self : m * B.X.cross B.X = m
  u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ
  hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u)
  fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ
  hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl
  supp : SupportedUnitalProduct 1 (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
    (bundleUnitVec M xfer roots conj keep positive d hpc B fl)
  frob : SpecialDaggerFrobeniusMatrix (bundleProductMap M xfer roots conj keep positive d hpc B U ml)
    (bundleUnitVec M xfer roots conj keep positive d hpc B fl) 1

end SymPlGH.Paper.Section15Steps
