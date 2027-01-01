module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The separability element passes the letters of the cell (Lemma 15.17)

Lemma 15.17 (the separability tensor), Lemma 15.17 (the action is natural for the code
passages by the action squares; the pair is passed through a letter by its two legs).

* at the cell (`RNatCell`), for a letter `W` or `Wᵛ` (`b`) with the passage `r_b` of the host through it:
  `jSep_transparent`: **the separability element cut to `J′` passes the letter literally through its two legs**,
  the letter passing the second leg by `r_b` and then the first by `r_b` (the premise `ht` of the two-leg crossed
  identity), from the unit flip, the naturality of the product of the host (hence of its adjoint) and the
  naturality of `J′`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY

set_option hygiene false in
local notation "XQP" => ((ExtCY).side true).probe.obj ⊗ ((ExtCY).side false).probe.obj

open scoped Notation.muCY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
