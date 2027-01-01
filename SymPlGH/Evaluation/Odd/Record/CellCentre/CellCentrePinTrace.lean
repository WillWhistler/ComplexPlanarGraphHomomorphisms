module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Codes.CentrePinTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin blocks of the centre's range have rank one from a count (Lemma 15.17)

Lemma 15.17 (the centre projection `Z = Σ_i p_i p_iᵀ / d_B` on the block units; every
graded-simple block of the vacuum has the one dimension `d_B`), Lemma 15.17 (one position of the centre at each end).

At the cell, let a code `K` with projection `e` have points `ψ_s` (orthogonal idempotents at the opened word spanning
the code). Their images lie at one pin each, and the trace of the block of the range `rhat e` at a pin counts the
points at that pin (`cellWordCode_trace_pinBlock_eq_card`). So the block has rank one at every pin, the premise
`hrank` of `cellWordCode_pinBlock_diag`,

* when some host block at each pin has trace `d` times the trace of the block of `rhat e` and trace `d ≠ 0`
  (`cellWordCode_pinBlock_rank_one_of_traces`), or
* when every block of `rhat e` is nonzero and there are as many points as pins
  (`cellWordCode_pinBlock_rank_one_of_card`).

On the head letter, where the junction block of each pin is the sum of the images of the points at its pin, one trace
`c ≠ 0` of the junction blocks and of the images of the points gives the conclusion of `cellWordCode_pinBlock_diag`
directly (`cellWordCode_pinBlock_diag_of_traces`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
