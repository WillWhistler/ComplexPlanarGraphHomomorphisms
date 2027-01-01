module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The action of the pair of hosts in the middle of the pair at the cell (Lemma 15.17)

Lemma 15.17, Section 15 (the
realized units of the two probes in `Wᵛ W Wᵛ W`).

At the cell of a support pair (`RNatCell`), the word `W (P_t P_f)(P_t P_f) Wᵛ` (`jMidSrc`) is the word of two host
letters inserted between the wire and its dual. The action of the pair of hosts in the middle of the pair
(`jMid : W (P_t P_f)(P_t P_f) Wᵛ ⟶ W Wᵛ`) is the right action of the first host on `W` and the left action of the second
host on `Wᵛ`, each probe acting through its realized unit in `Wᵛ W Wᵛ W` (`cellUnitReal`) and each `W Wᵛ` contracted
by the cap (`ChainData.pairMiddle`). It is actual (`jMid_actual`), so its reading at the opened words is a member with
algebraic entries (`jMid_rhat_mem`, `jMid_rhat_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.ExtCY_2 Notation.URealY_2

/-- **The host letter of the cell**, `P_t P_f`. -/
abbrev jHostLetters : Detectors.Alpha.AWords (LObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
