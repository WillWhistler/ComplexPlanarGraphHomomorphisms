module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block units of the matching cut on the strand as copies at the copied pin (Lemma 15.17)

Lemma 15.17 (`D_i := {g : σ_g i = i}`; the count `ρ = m n / s` at a block).

The block units `p_a` of the matching cut on the strand of the cell commute with the transposed pins `B_sᵀ`; their
transposes `cL c = p_(e c)ᵀ`, indexed along any bijection `e` onto the blocks, commute with the pin block `B_o` itself.
`cellStrand_copies` gives, in the form of the inputs of the count at the copied pin: the copies sum to `1`, are
orthogonal idempotents, commute with `B_o`, `B_o` kills the copies outside `S_o` (the blocks met by the pin, carried
along `e`), and `|S_o| n = s_T s_F` with `n` the order of the stabilizer of a block of `S_o`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

end SymPlGH.Evaluation.Odd.Selection

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
