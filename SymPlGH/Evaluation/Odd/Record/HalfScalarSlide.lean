module

public import SymPlGH.Evaluation.Odd.Record.PairScalarTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Scalar half-passages slid from the centre (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the slide to
the centre; the position maps of the centre into the comparison code, natural for the passages).

A map `f` from the coordinates of the centre onto the support of a code (`f fᴴ = P`, `f P_Z = f`), natural for the
passages of the two codes through a strand (`B(y', y) f = f B_Z(y', y)` on the blocks of the entries), carries scalar
blocks `α_Z` of the passage of the centre on its support to the scalar blocks `f α_Z fᴴ` of the passage of the code on
its support (`supportScalar_of_natural`). At the comparison codes this gives `JHalfScalar` from the scalar
half-passages of the centre and the position maps (`jHalfScalar_of_centre`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word

/-! ### Passages permuting points: the scalar magic matrix -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

end SymPlGH.Evaluation.Odd.Record
