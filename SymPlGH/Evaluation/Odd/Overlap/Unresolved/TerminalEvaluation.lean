module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TerminalSplit
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairEvaluation
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledEvaluation
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementProgram

/-!
# The computation of the terminal case

Theorem 15.22: a spinor list in terminal form
has an overlap program, from the split into labelled and paired positions (`terminalSplit`), the
evaluation of pair products by cycle traces (`pairEvaluation`) and the coset quadratic sum of the
labelled products (`labelledEvaluation`). With the transport along refinements, the terminal case
follows from its structure statement (`terminalCase_of_structure`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- **The computation of the terminal case** (Theorem 15.22). -/
theorem terminalFormEvaluation : TerminalFormEvaluation :=
  terminalSplit pairEvaluation labelledEvaluation

/-- **The terminal case of Theorem 15.22 from the structure of the terminal case.** -/
theorem terminalCase_of_structure (hs : TerminalStructure) : TerminalCase :=
  terminalCase_of hs terminalFormEvaluation refinement_transport

end SymPlGH.Evaluation.Odd.Overlap
