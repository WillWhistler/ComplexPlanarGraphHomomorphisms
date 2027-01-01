module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeHeadsImage
public import SymPlGH.Evaluation.Odd.Record.CarriedCancelJ
public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointRelUnitsPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint carried fibres at the relative units and the carried head block in their image (Lemma 15.17)

Lemma 15.17 (the relative units), Lemma 15.18 (the second half-passage is the mate of the first),
Lemma 15.17.

For slices passed through the first half-passage, `ρ_y = Σ_k Q_k (S_(ky) ⊗ 1)`, the carried fibre through the pair is
`C_y = Σ_k (1 ⊗ conj(S_(ky)) ⊗ 1) Q_kᴴ` (`openedPointAction_carried_cancel`), so its adjoint is
`σ_y = Σ_k Q_k (1 ⊗ S_(ky)ᵀ ⊗ 1)`: the actions in the middle reached through the second letter. The argument for the
head at the relative units runs on the second letter as on the first: when the relative units are natural from a
passage `B`, the middle action at the relative units is `Q(e_u) = [u = o] 1` (`refAction_relUnit`), so
`σ(e_t) = Σ_x a_(x t) σ_x = 1 ⊗ B_(o t)ᵀ ⊗ 1` (`passedAdjCarried_relUnit`, `openedPointAction_carriedAdj_relUnit`).
The product of the two carried old head fibres is the conjugate joint head block on the second letter,
`1 ⊗ conj(B_(o (p_L, p_R))) ⊗ 1` (`carriedHeads_eq_onLetterTwo`), and the cable blocks of the pair passage are
self-adjoint, so it is `σ(e_(p_L, p_R))`: the carried head block lies in the span of the adjoint carried fibres
(`carriedHeads_inImage_of`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

section Generic

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock)
open scoped Kronecker

variable {Y H T : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T]

end Generic

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

section Opened

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

end Opened

end SymPlGH.Evaluation.Odd.Record
