module

public import SymPlGH.Paper.Section15CentreSummandStates
public import SymPlGH.Paper.Section15CentreWireFinal

/-!
# The summand columns are balanced at the centre wire of a component

`FineCut.summandBalanced`: the summand columns are natural for the right action of the centre-refined reference on
its opening by the host (`FineCut.SummandBalanced`), from `FineCut.summand_balanced`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The summand columns are balanced at the centre wire of a component.** -/
theorem FineCut.summandBalanced : FineCut.SummandBalanced c := FineCut.summand_balanced c

end SymPlGH.Paper.Section15
