module

public import SymPlGH.Problem.Medial.MedialEvenCrossings
/-!
# The Ising product on the graph of medial strands

For every unordered pair of distinct medial strands, the number of
crossing sites is even. A strand labelling therefore contributes the
square of the local edge weight once per two crossings. Self-crossings
have equal strand labels and contribute exponent zero.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open scoped Classical BigOperators

noncomputable section

/-- Disagreement of the Boolean labels on an unordered strand pair. -/
def pairDisagreement
    (code : MapCode) (hwell : code.WellFormed)
    (labels : Strand code hwell → ZMod 2) :
    Sym2 (Strand code hwell) → ℕ :=
  Sym2.lift ⟨fun first second =>
    if labels first = labels second then 0 else 1, by
      intro first second
      by_cases heq : labels first = labels second
      · exact (ite_eq_left heq).trans (ite_eq_left heq.symm).symm
      · have hne : labels second ≠ labels first := Ne.symm heq
        exact (ite_eq_right heq).trans (ite_eq_right hne).symm⟩

/-- The disagreement of a pair of strands is zero when their labels agree and one otherwise. -/
@[simp] theorem pairDisagreement_mk
    (code : MapCode) (hwell : code.WellFormed)
    (labels : Strand code hwell → ZMod 2)
    (first second : Strand code hwell) :
    pairDisagreement code hwell labels s(first, second) =
      if labels first = labels second then 0 else 1 :=
  rfl

end
end SymPlGH.Medial
