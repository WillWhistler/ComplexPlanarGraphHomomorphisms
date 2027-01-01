module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart at the copied pair from the turned action read at the pins (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Lemma 15.17 (the turned action of a vector of the
centre at each pin is a multiple of the block of the pin).

For an actual chart `χ : H → W Wᵛ` landing in the cut, the right leg read at the pin `t` is `Q_t X_a Q_t`, with `X_a`
the chart at the copied pair with its first letter turned (`cellMidR_legR_of_cut`) and `Q_t` the blocks of the pins
through `Wᵛ` at the copied pair, orthogonal idempotents summing to `1`. So if a combination `Σ_a y_a` of the right
legs reads at every pin `t` as `λ_t Q_t`, and the combined chart `X_y = Σ_a y_a X_a` commutes with the blocks, then
`X_y = Σ_t λ_t Q_t` (`legRChart_eq_sum_pins`): the turned action read at the pins is the chart at the copied pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.CRY Notation.CRc Notation.EDagY

/-- The blocks of the pins through `Wᵛ` at the copied pair sum to `1`. -/
theorem sum_cellWvPinBlock : ∑ t, cellWvPinBlock Y (cellPairPt S) t = 1 :=
  (cellWvB_magic Y).rowSum (cellPairPt S)

/-- The blocks of the pins through `Wᵛ` at the copied pair are idempotent. -/
theorem cellWvPinBlock_copied_idem (t : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) t * cellWvPinBlock Y (cellPairPt S) t = cellWvPinBlock Y (cellPairPt S) t :=
  (cellWvB_magic Y).idempotent (cellPairPt S) t

end RNatCell

end SymPlGH.Evaluation.Odd.Record
