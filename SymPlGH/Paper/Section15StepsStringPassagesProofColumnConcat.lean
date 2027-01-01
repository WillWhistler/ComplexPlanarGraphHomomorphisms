module

public import SymPlGH.Paper.Section15StepsStringPassagesProofConcat
public import SymPlGH.Paper.Section15StepsColumnsStringPassages

/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the concatenation of the gluing map

The concatenation `listConcatC` of the gluing map on the other side (Lemma 15.39) is the concatenation `concatGen` of
a wire with lists `listL k` and any second wire, so it is a coisometry with the Gram matrix of the product over the
list algebra.

* `listConcat_eq_concatGenColumn`: `listConcatC = concatGen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

/-- The concatenation of the gluing map on the other side is `concatGen`. -/
theorem listConcat_eq_concatGenColumn {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (outerCodeFamily _ _ M.hL M.hR).Carrier X) :
    listConcatC M k Pc (Y := Y) = concatGen (listL k) Pc := rfl

end Corner

end SymPlGH.Paper.Section15Steps
