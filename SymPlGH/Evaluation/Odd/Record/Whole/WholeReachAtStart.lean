module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

/-!
# The atom reached through a piece from the charts at the starting atom

Lemma 15.17 (at `e` the algebra in the fibre is a full matrix algebra, and exactly
one `k` has `r := e Θ k = e Θ ≠ 0`; the dual at `k` gives `Θ k = e Θ`).

The one-sided cut of a reader at an atom `e` needs the charts only at `e`: with lawful local charts of the readers cut
by `e`, every scalar idempotent `k` cuts `e Θ_a` on the right to zero or to `e Θ_a` (`ocut_rcut_reader_cases_at`), so
exactly one atom `k` has `e Θ_a k = e Θ_a ≠ 0` (`exists_weak_of_cutCharts`, `weak_unique`): the weak transport
`weakReach`. Distinct atoms are orthogonal (`atom_eq_or_orth`). When moreover the atoms act by zero or one on the
right of the mate cut by `k`, the weak transport is the transport, `e Θ_a = Θ_a k` (`ocut_eq_rcut_of_weak`), and the
atom reached through the piece is `k` (`reach_eq_some_of_weak`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **Two atoms are equal or orthogonal.** -/
theorem atom_eq_or_orth (k k' : W.Atom) : k = k' ∨ R.prod k.1 k'.1 = 0 := by
  rcases atom_prod_cases k k'.2.1 k'.2.2.1 k'.2.2.2.1 with h | h
  · left
    have hle : R.prod k'.1 k.1 = k.1 := (prod_comm_of_central k'.2.1.1 k.1).trans h
    rcases k'.2.2.2.2.2 k.1 k.2.1 k.2.2.1 k.2.2.2.1 hle with h0 | h0
    · exact absurd h0 k.2.2.2.2.1
    · exact Subtype.ext h0
  · exact Or.inr h

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
