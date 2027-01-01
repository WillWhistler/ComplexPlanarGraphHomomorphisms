module

public import SymPlGH.Paper.Section15StepsCornerDual

/-!
# Lemma 15.34 in full

* `Corner.lemma_15_34_full`: **Lemma 15.34 ((7c) the two squares)**: the two actions of the fine classes of rows on
  the corner wire `Y` and the two actions on the dual corner wire `Ȳ` commute with the passages (15.squares).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **Lemma 15.34 ((7c) the two squares)**: the two actions `a(d ⊗ y) = ȷ(d) y` and `a'(y ⊗ d) = ȷ(d) y` of the fine
classes of rows on the corner wire `Y` commute with the passages (15.squares),
`c (1 ⊗ a) = (a ⊗ 1)(1 ⊗ c)(σ ⊗ 1)` and `c (1 ⊗ a') = (a' ⊗ 1)(1 ⊗ σ)(c ⊗ 1)` (`two_squares`, in entries), and so do
the two actions `ȷ(d)‾` on the dual corner wire `Ȳ`, with the mate `c̄` of the corner passage (`two_squares_dual`). -/
theorem lemma_15_34_full : type_of% (two_squares_core M) ∧ type_of% (two_squares_dual M) :=
  ⟨two_squares_core M, two_squares_dual M⟩

/-- **Lemma 15.34 ((7c) The two squares).** The printed statement: `lemma_15_34_full`. -/
alias two_squares := lemma_15_34_full

end Corner

end SymPlGH.Paper.Section15Steps
