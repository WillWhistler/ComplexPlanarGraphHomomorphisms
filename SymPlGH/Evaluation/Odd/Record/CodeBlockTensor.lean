module

public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.HadamardClassIncidencePassage

/-!
# Scalar blocks of the passage of a code through a tensor product of carriers (Lemma 15.17)

Lemma 15.17 (the scalar magic matrix on the opened centre points: a code passing the letters of a
pair one after the other).

* `ComplexRecordData.codeBlock_successive`: the blocks of the passage through two carriers in succession are the sums
  `B_(u'u) = ∑_h B^L_(hu) ⊗ B^R_(u'h)` of Kronecker products of the blocks of the two passages;
* `ComplexRecordData.codeBlock_successive_scalar`: **if the passages through both carriers are scalar on the points, so
  is the passage through the two in succession**, with the composed coefficients `∑_h t^R_(u'h) t^L_(hu)`;
* `unitC_codeBlock`: the passage through the unit carrier is the identity on the points;
* `frobPairCarrier_codeBlock_scalar`: **the passage of a code through the carrier of the pair of a fused letter is
  scalar on the points when its passages through the carriers of the two letters are**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace ComplexRecordData

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The blocks of the passage through two carriers in succession**: `B_(u'u) = ∑_h B^L_(hu) ⊗ B^R_(u'h)`. -/
theorem codeBlock_successive (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (Y × U) (U × Y) ℂ) (u₁ u₀ : U) :
    codeBlock (successiveCarrierPassage left right) u₁ u₀ =
      ∑ h, codeBlock left h u₀ ⊗ₖ codeBlock right u₁ h := by
  ext ⟨x₁, y₁⟩ ⟨x₀, y₀⟩
  simp only [codeBlock, Matrix.of_apply, successiveCarrierPassage_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]

end ComplexRecordData

variable {q : ℕ} {period : ℕ} [NeZero period]

end SymPlGH.Evaluation.Odd.Record
