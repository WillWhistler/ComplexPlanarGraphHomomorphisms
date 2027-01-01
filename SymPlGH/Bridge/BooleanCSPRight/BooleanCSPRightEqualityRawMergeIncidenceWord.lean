module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeSelf

/-!
# Ordered incidence word after one numeric equality fusion

The source's flattened right-port word is changed only by deleting
both ports of the selected equality occurrence and redirecting every
remaining reference to its surviving variable. This is the exact
right-major edge order required by a physical rotation splice.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- Number of old right-port occurrences preceding the selected
constraint row. -/
def RawInstance.scopePrefixCount
    (code : RawInstance)
    (selected : Fin code.constraints.length) : ℕ :=
  ((code.constraints.take selected.val).flatMap RawConstraint.scope).length

/-- The paid numeric merge preserves the survivor right-port order
and replaces precisely the removed variable's numeric name. -/
theorem RawInstance.eraseEqualityKeepSlot_scopeOccurrenceRow
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) :
    (code.eraseEqualityKeepSlot selected first second).scopeOccurrenceRow =
      ((code.constraints.eraseIdx selected.val).flatMap RawConstraint.scope).map
        (fun vertex => if vertex = second.val then first.val else vertex) := by
  simp [RawInstance.eraseEqualityKeepSlot,
    RawInstance.scopeOccurrenceRow, RawConstraint.redirectVariable,
    List.flatMap_map, List.map_flatMap]

/-- In right-major order, the selected row's ports form one contiguous
block, and every other port retains its original relative position. -/
theorem RawInstance.eraseEqualityKeepSlot_scopeBlock
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) :
    (code.eraseEqualityKeepSlot selected first second).scopeOccurrenceRow =
      (((code.constraints.take selected.val).flatMap RawConstraint.scope) ++
        ((code.constraints.drop (selected.val + 1)).flatMap RawConstraint.scope)).map
        (fun vertex => if vertex = second.val then first.val else vertex) := by
  rw [code.eraseEqualityKeepSlot_scopeOccurrenceRow,
    List.eraseIdx_eq_take_drop_succ, List.flatMap_append]

/-- With a literal binary equality row, the output has exactly two
fewer numbered incidence edges, including repeated endpoint names. -/
theorem RawInstance.eraseEqualityKeepSlot_scopeCount_binary
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hbinary : (code.constraints.get selected).scope.length = 2) :
    (code.eraseEqualityKeepSlot selected first second).scopeOccurrenceRow.length + 2 =
      code.scopeOccurrenceRow.length := by
  rw [code.eraseEqualityKeepSlot_scopeBlock]
  simp only [List.length_map, List.length_append]
  have hsource : code.scopeOccurrenceRow =
      (code.constraints.take selected.val).flatMap RawConstraint.scope ++
        (code.constraints.get selected).scope ++
        (code.constraints.drop (selected.val + 1)).flatMap RawConstraint.scope := by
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
  rw [hsource]
  simp only [List.length_append, hbinary]
  omega

end SymPlGH.Problem.CSP
