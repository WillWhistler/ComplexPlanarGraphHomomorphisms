module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalContraction

/-!
# Canonical edge survivor numbering after right EQ₂ fusion

Deleting the two consecutive right-major incidence IDs of the selected
binary equality row leaves a canonical order on every other physical
edge. The equivalence here is the numbering needed to identify the
two-step contraction carrier with a printed `RawCode`.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- The old edge index corresponding to a new right-major edge index
after deleting positions `blockStart` and `blockStart+1`. -/
def rightEqualityOldEdge
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin (edgeCount - 2)) : Fin edgeCount :=
  ⟨if edge.val < blockStart then edge.val else edge.val + 2, by
    split_ifs with h
    · omega
    · omega⟩

/-- The new edge index of an old surviving right-major edge. -/
def rightEqualityNewEdge
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : {old : Fin edgeCount // old.val ≠ blockStart ∧
      old.val ≠ blockStart + 1}) : Fin (edgeCount - 2) :=
  ⟨if edge.val.val < blockStart then edge.val.val else edge.val.val - 2, by
    split_ifs with h
    · omega
    · omega⟩

/-- The two explicit arithmetic shifts are mutually inverse, including
when the selected equality row is first or last. -/
def rightEqualitySurvivorEdgeEquiv
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    Fin (edgeCount - 2) ≃
      {old : Fin edgeCount // old.val ≠ blockStart ∧
        old.val ≠ blockStart + 1} where
  toFun edge := ⟨rightEqualityOldEdge edgeCount blockStart hbinary edge, by
    constructor <;> intro heq <;>
      dsimp [rightEqualityOldEdge] at heq <;>
      split_ifs at heq <;> omega⟩
  invFun edge := rightEqualityNewEdge edgeCount blockStart hbinary edge
  left_inv edge := by
    apply Fin.ext
    simp only [rightEqualityNewEdge, rightEqualityOldEdge]
    split_ifs <;> omega
  right_inv edge := by
    apply Subtype.ext
    apply Fin.ext
    simp only [rightEqualityNewEdge, rightEqualityOldEdge]
    split_ifs <;> omega

/-- Surviving edges before the erased block keep their numbers. -/
@[simp] theorem rightEqualitySurvivorEdgeEquiv_val_lt
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin (edgeCount - 2))
    (h : edge.val < blockStart) :
    ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary edge).val).val =
      edge.val := by
  simp [rightEqualitySurvivorEdgeEquiv,
    rightEqualityOldEdge, h]

/-- Surviving edges after the erased block move up by two. -/
@[simp] theorem rightEqualitySurvivorEdgeEquiv_val_ge
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin (edgeCount - 2))
    (h : blockStart ≤ edge.val) :
    ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary edge).val).val =
      edge.val + 2 := by
  simp [rightEqualitySurvivorEdgeEquiv,
    rightEqualityOldEdge, Nat.not_lt.mpr h]

/-- The right-major survivor map preserves every retained ordered
scope entry.  The two selected entries may be equal; only their
physical positions are removed. -/
theorem rightEquality_removeBinaryBlock_getElem
    {α β : Type*} (before after : List α) (first second : α)
    (translate : α → β)
    (index : ℕ) :
    ((before ++ after).map translate)[index]? =
      ((before ++ [first, second] ++ after)[
        if index < before.length then index else index + 2]?).map translate := by
  by_cases h : index < before.length
  · simp only [ite_eq_left h, List.getElem?_map]
    rw [List.getElem?_append_left h]
    rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_cons,
        List.length_nil]
      omega)]
    rw [List.getElem?_append_left h]
  · have hafter : before.length ≤ index := Nat.le_of_not_lt h
    simp only [ite_eq_right h, List.getElem?_map]
    rw [List.getElem?_append_right hafter]
    rw [List.getElem?_append_right (by
      simp only [List.length_append, List.length_cons,
        List.length_nil]
      omega : (before ++ [first, second]).length ≤ index + 2)]
    congr 1
    simp only [List.length_append, List.length_cons, List.length_nil]
    simp only [show 0 + 1 + 1 = 2 by omega,
      Nat.add_sub_add_right]

end SymPlGH.Bridge

namespace SymPlGH.Problem.CSP

/-- Every output scope occurrence reads the old physical edge with
the exact two-position survivor shift, followed by the variable-name
fusion.  This holds for all natural positions, including out of range. -/
theorem RawInstance.eraseEqualityKeepSlot_scopeAtOldEdge
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hscope : (code.constraints.get selected).scope =
      [first.val, second.val])
    (position : ℕ) :
    (code.eraseEqualityKeepSlot selected first second).scopeOccurrenceRow[
      position]? =
    (code.scopeOccurrenceRow[
      if position < code.scopePrefixCount selected then position
      else position + 2]?).map
        (fun vertex => if vertex = second.val then first.val else vertex) := by
  rw [code.eraseEqualityKeepSlot_scopeBlock,
    code.scopeOccurrenceRow_split_selected selected, hscope]
  exact SymPlGH.Bridge.rightEquality_removeBinaryBlock_getElem
    ((code.constraints.take selected.val).flatMap RawConstraint.scope)
    ((code.constraints.drop (selected.val + 1)).flatMap RawConstraint.scope)
    first.val second.val
    (fun vertex => if vertex = second.val then first.val else vertex)
    position

end SymPlGH.Problem.CSP
