module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
/-!
# The slices of the host action of the centre in the span of the products of the head slices (Lemma 15.17)

See Lemma 15.17.

The pins of a pair word are the pairs of points `p = (p_L, p_R)` of the two old codes, and the block of the pin on the
head letter is the product `B^L_(r_L p_L) B^R_(r_R p_R)` of the blocks of the passages of the two old codes at their
copied points. When the coordinates `w` of the opened word of the centre act on the head letter by combinations of
these blocks, `A_(j, w) = Σ_p a_(j w p) B^L_(r_L p_L) B^R_(r_R p_R)`, the adjoint slice of the host action of the centre
at a vector `h` of its code is `Σ_p conj χ_(j h)(p) α_p β_p`, with `α`, `β` the adjoint slices of the actions of the
old codes at their copied points and `χ_(j h)(p) = Σ_w emb_(w h) a_(j w p)`
(`ResolvedChargedData.centreHostAction_slice_headSpan`): the span premise of the reading of a refined slot piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

namespace ResolvedChargedData

private theorem sum_kron_one'' {ι A B : Type} [Fintype ι] [Fintype B] [DecidableEq B] (M : ι → Matrix A A ℂ) :
    (∑ i, M i) ⊗ₖ (1 : Matrix B B ℂ) = ∑ i, M i ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
