module

public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15BundlesCentreProducts

@[expose] public section

/-!
# Lemma 15.67(a): the label wires of the grades and the centre as bundles with products

The label wire of the grades of each side, with the copying product and the unit `Σ_γ e_γ`, and the centre, with the
normalised product `c^{-1/2} ι^* m (ι ⊗ ι)` and unit `c^{1/2} ι^* 𝟙`, are bundles with a product and a unit: the
products and the units are nonzero multiples of maps of `𝔉₀`, the products are unchanged when preceded by the
self-passages of the objects, and they form special dagger Frobenius algebras.

* `gradeLabelWithProduct`: **the label wire of the grades of the side `b` as a bundle with a product**;
* `centreWithProduct`: **the centre as a bundle with a product**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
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

/-- **The label wire of the grades of the side `b` as a bundle with a product** (Lemma 15.67(a)): the copying product
and the unit `Σ_γ e_γ`. -/
def gradeLabelWithProduct (hpc : IsPlace M bundleSort pc) (b : Bool) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofObjectLaws M xfer roots conj keep positive d hpc
    (gradeLabelBundle M xfer roots conj keep positive d hpc b)
    (gradeLabelBundle_mul_F0 M xfer roots conj keep positive d hpc b)
    (gradeLabelBundle_self M xfer roots conj keep positive d hpc b)
    (gradeLabelBundle_unit_F0 M xfer roots conj keep positive d hpc b) (gradeLabel_laws b)

/-- **The centre as a bundle with a product** (Lemma 15.67(a)): the normalised compression of the product of the
doubled wire and its unit. -/
def centreWithProduct (hpc : IsPlace M bundleSort pc) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofObjectLaws M xfer roots conj keep positive d hpc
    (centreBundle M xfer roots conj keep positive d hpc)
    (centreBundle_mul_F0 M xfer roots conj keep positive d hpc)
    (centreBundle_self M xfer roots conj keep positive d hpc)
    (centreBundle_unit_F0 M xfer roots conj keep positive d hpc)
    (centreBundle_laws M xfer roots conj keep positive d hpc)

end SymPlGH.Paper.Section15Steps
