module

public import SymPlGH.Paper.Section15BundlesLabelsCentreWithProducts
public import SymPlGH.Paper.Section15BundlesPairProducts
public import SymPlGH.Paper.Section15BundlesJointNumbering
public import SymPlGH.Paper.Section15ConjBundlesWithProducts

@[expose] public section

/-!
# Lemma 15.67(a): the family of the label wires of the grades, the centre, `J` and `J′`, and one numbering

The label wires of the grades of the two sides, the centre, and the two structures `J`, `J′` of piece labels are
bundles with a product and a unit (Lemma 15.67(a), (CA1) to (CA4)). They form one family `W`, indexed by
`Bool ⊕ (Unit ⊕ Bool)`; with the coarse label wires it is one family of codes, and one numbering of the whole family
is adjoined to every string of legs (`bundles_one_numbering`).

* `PartCIndex`, `partCFamily`: **the family of the bundles of Lemma 15.67(a)**;
* `partC_one_numbering`: **Lemma 15.67** for this family.
-/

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
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The index of the family of Lemma 15.67(a): the label wire of the grades of the side `b` (`inl b`), the centre
(`inr (inl ())`), and `J` (`inr (inr true)`) and `J′` (`inr (inr false)`). -/
abbrev PartCIndex : Type := Bool ⊕ (Unit ⊕ Bool)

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

/-- **The family of the bundles of Lemma 15.67(a)**: the label wires of the grades, the centre, `J` and `J′`, each
with its product and unit; `J′` is the conjugate `J̄` with the conjugate product and unit (Lemma 15.66). -/
def partCFamily (hpc : IsPlace M bundleSort pc) :
    PartCIndex → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc
  | .inl b => gradeLabelWithProduct M xfer roots conj keep positive d hpc b
  | .inr (.inl _) => centreWithProduct M xfer roots conj keep positive d hpc
  | .inr (.inr true) => pairLoopsWithProduct M xfer roots conj keep positive d hpc true
  | .inr (.inr false) => conjPairsWithProduct M xfer roots conj keep positive d hpc

/-- **Lemma 15.67** for the family of the label wires of the grades, the centre, `J` and `J′`: the bundles with their
realisable products and units, their passages, the joint family of codes with the coarse label wires, and one
numbering of the whole family adjoined to every string of legs (`bundles_one_numbering`). -/
theorem partC_one_numbering (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    type_of% (bundles_one_numbering M lxfer (partCFamily M xfer roots conj keep positive d hpc)) :=
  bundles_one_numbering M lxfer (partCFamily M xfer roots conj keep positive d hpc)

end SymPlGH.Paper.Section15Steps
