module

public import SymPlGH.Paper.Section14RecordOutcomeBelow

/-!
# The words of the cups, placed cups and closings of the closed record of an outcome (Section 14.10)

The nodes of the expressions of a record with the invariants of the run refer to words of its program
(`RunInv.exprsBelow`): the word of a cup, of a placed cup and of a closing lies on the program. So it is at the closed
record of an outcome of the run (`Section14Pieces.outcome_wordsBelow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The words of the cups, placed cups and closings of a record with the invariants of the run lie on its
program.** -/
theorem RunInv.wordsBelow {K : RecordKit} {r : Record} (hi : RunInv K r) (i p : ℕ)
    (h : r.exprs[i]? = some (ENode.cup p) ∨ (∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) ∨
      ∃ a n, r.exprs[i]? = some (ENode.close a n p)) :
    p < r.program.length := by
  rcases h with h | ⟨a, n, h⟩ | ⟨a, n, h⟩
  · exact hi.exprsBelow _ (List.mem_of_getElem? h)
  · exact hi.exprsBelow _ (List.mem_of_getElem? h)
  · exact hi.exprsBelow _ (List.mem_of_getElem? h)

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The words of the cups, placed cups and closings of the closed record of an outcome of the run lie on its
program.** -/
theorem outcome_wordsBelow {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) (i p : ℕ)
    (hp : r.exprs[i]? = some (ENode.cup p) ∨ (∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) ∨
      ∃ a n, r.exprs[i]? = some (ENode.close a n p)) :
    p < r.program.length :=
  (S.outcome_spec h).2.2.2.2.1.wordsBelow i p hp

end Section14Pieces

end SymPlGH.Paper.Section14Record
