module

public import SymPlGH.Decision.Branch.Search
public import SymPlGH.Decision.Branch.RelComplete
public import SymPlGH.Decision.Branch.RelProg

/-!
# The reduction of Lemma 45.1 in the search

Lemma 45.1(c) (if all odd moments vanish, the two preliminary checks and the
reduction to the sorted problem). At a code of the branch
`ordinaryEven` the denoted sheet is ordinary with a normalized lift of order at
least two and vanishing odd moments (`branchOf_ordinary`), so `relB_sound` and
`relB_complete` give the two properties of the check used by `evenSearch`:
`relB_relSound` (given `AllEvenSortedReverse`) and `relB_relComplete`.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Compile.Bal

/-- A code on the ordinary even branch denotes an ordinary edge problem of some presentation. -/
theorem ordinary_of_even {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .ordinaryEven)
    (hd : Denotes c S) : ∃ (q : ℕ) (P : SymPlGH.GHStatement.Presentation q), S = .ordinary P := by
  have ho : c.ordinary = true := branchOf_mode.1 (.inr hb)
  cases S with
  | ordinary P => exact ⟨_, P, rfl⟩
  | sorted F B =>
    have := hd.1
    rw [ho] at this
    exact absurd this (by simp [EdgeProblem.isOrdinary])

/-- **Soundness of the reduction check** in the search (Lemma 45.1). -/
theorem relB_relSound (rev : AllEvenSortedReverse) : RelSound relB := by
  intro c c' ν S hb hd hS h
  obtain ⟨q, P, rfl⟩ := ordinary_of_even hb hd
  obtain ⟨h2, hodd⟩ := (branchOf_ordinary hd hS).2.1.1 hb
  exact relB_sound rev hd hS h2 hodd h

end SymPlGH.Decision.Branch
