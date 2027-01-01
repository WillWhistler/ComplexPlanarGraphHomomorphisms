module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeIncidenceWord

/-!
# The two numbered edges at a selected right equality row

The official CSP incidence numbering is right-major.  This identifies
the two physical edges deleted by equality fusion even when the selected
row occurs among repeated labels or has repeated variable names.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- Split the complete right-major occurrence word at one selected
constraint, retaining the exact ordered selected scope. -/
theorem RawInstance.scopeOccurrenceRow_split_selected
    (code : RawInstance)
    (selected : Fin code.constraints.length) :
    code.scopeOccurrenceRow =
      ((code.constraints.take selected.val).flatMap RawConstraint.scope) ++
        (code.constraints.get selected).scope ++
        ((code.constraints.drop (selected.val + 1)).flatMap RawConstraint.scope) := by
  unfold RawInstance.scopeOccurrenceRow
  have hsplit : code.constraints =
      code.constraints.take selected.val ++
        [code.constraints.get selected] ++
        code.constraints.drop (selected.val + 1) := by
    calc
      code.constraints = code.constraints.take selected.val ++
          code.constraints.drop selected.val := by
            exact (List.take_append_drop selected.val code.constraints).symm
      _ = code.constraints.take selected.val ++
          [code.constraints.get selected] ++
            code.constraints.drop (selected.val + 1) := by
              rw [List.drop_eq_getElem_cons selected.isLt]
              simp
  have hflat := congrArg (List.flatMap RawConstraint.scope) hsplit
  simpa only [List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_assoc] using hflat

/-- The first selected equality port is precisely the prefix-length
edge in the physical right-major code. -/
theorem RawInstance.scopeOccurrenceRow_selectedFirst
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : ℕ)
    (hscope : (code.constraints.get selected).scope = [first, second]) :
    code.scopeOccurrenceRow[code.scopePrefixCount selected]? = some first := by
  rw [code.scopeOccurrenceRow_split_selected selected, hscope]
  simp [RawInstance.scopePrefixCount]

/-- The second selected equality port is the next physical edge,
regardless of equal endpoint variable IDs. -/
theorem RawInstance.scopeOccurrenceRow_selectedSecond
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : ℕ)
    (hscope : (code.constraints.get selected).scope = [first, second]) :
    code.scopeOccurrenceRow[code.scopePrefixCount selected + 1]? = some second := by
  rw [code.scopeOccurrenceRow_split_selected selected, hscope]
  simp [RawInstance.scopePrefixCount]

end SymPlGH.Problem.CSP
