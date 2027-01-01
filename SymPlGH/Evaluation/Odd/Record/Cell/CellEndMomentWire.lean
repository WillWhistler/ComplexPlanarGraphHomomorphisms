module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentLegs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The channel of the passed centre on the right legs from its action on the wire twin (Section 15)

Lemma 15.17 (the closure of the passed centre; frame coordinates for the trace).

If the channel `B ↦ Σ_z A_z B A_zᴴ` carries every right leg `X_a` of the wire twin to `Σ_b K(b, a) X_b` (the reading
of the closed leg) and `K` keeps the range of the label chart, `K U₀ = U₀ D`, then it carries every right
leg `X(y)` of a label to `Σ_g D(g, y) X(g)` (`labelLegR_channel_of_wire`), and the total moment of the passed centre is
`tr D` (`labelLegR_endMoment_of_wire`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (U₀ : Matrix Y.strandIdx Lab ℂ)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
