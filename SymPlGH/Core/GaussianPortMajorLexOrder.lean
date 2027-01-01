module

public import SymPlGH.Core.GaussianEdgeMajorRankOrder
public import SymPlGH.Core.KoszulMaskSign
public import SymPlGH.Core.GaussianRegularChartLaws
public import SymPlGH.Core.PortOrder
public import SymPlGH.Core.GaussianLocalModeInterleaving
public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# The supplied port-major Gaussian chart order is lexicographic

The canonical finite dependent-sum rank orders chart modes first by
tensor port and then by within-port Fock mode. The explicit
`ChartPortMajorOrder` resource therefore gives exactly this order on
the chart's own numeric indices. This is the local-order input for
identifying the chart-major occupied word with the public vertex and
port word.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement

/-- In the port-major numbering of modes, one mode precedes another exactly when it is
    lexicographically smaller in (port, mode). -/
theorem finSigmaFinEquiv_rank_lt_iff
    {ports : ℕ} (width : Fin ports → ℕ)
    (first second : Fin ports)
    (modeFirst : Fin (width first))
    (modeSecond : Fin (width second)) :
    (finSigmaFinEquiv (⟨first, modeFirst⟩ :
        Σ port : Fin ports, Fin (width port))).val <
      (finSigmaFinEquiv (⟨second, modeSecond⟩ :
        Σ port : Fin ports, Fin (width port))).val ↔
      first < second ∨
        (first = second ∧ modeFirst.val < modeSecond.val) := by
  rw [finSigmaFinEquiv_val_eq_edgeBlockPrefixOffset,
    finSigmaFinEquiv_val_eq_edgeBlockPrefixOffset]
  by_cases hsame : first = second
  · subst second
    simp only [lt_irrefl, false_or, true_and]
    omega
  · rcases lt_or_gt_of_ne hsame with hlt | hgt
    · have hsep := edgeBlockPrefixOffset_separated
        width first second hlt
      have hmode := modeFirst.isLt
      constructor
      · intro _
        exact Or.inl hlt
      · intro _
        omega
    · have hsep := edgeBlockPrefixOffset_separated
        width second first hgt
      have hmode := modeSecond.isLt
      constructor
      · intro h
        omega
      · intro h
        rcases h with h | h
        · exact False.elim ((not_lt_of_ge (le_of_lt hgt)) h)
        · exact False.elim (hsame h.1)

end SymPlGH.Core.Gaussian
