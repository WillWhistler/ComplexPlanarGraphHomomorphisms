module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRank

/-!
# Physical counter laws for the type-search rank

The controller's termination rank uses three literal stack counters:
entered frames, pending values, and stack depth. These equations expose
the changes made by each physical frame operation before proving the
rank descent of the complete source-paid controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The entered count of a stack counts its entered frames. -/
@[simp] theorem physicalTypeStackEnteredCount_cons
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackEnteredCount (frame :: rest) =
      (if frame.1 then 1 else 0) +
        physicalTypeStackEnteredCount rest := by
  cases h : frame.1 <;>
    simp [physicalTypeStackEnteredCount, h] <;>
    omega

/-- The pending count of `frame :: rest` is the number of pending values of `frame` plus the
    pending count of `rest`. -/
@[simp] theorem physicalTypeStackPendingCount_cons
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackPendingCount (frame :: rest) =
      frame.2.2.1.length +
        physicalTypeStackPendingCount rest := by
  simp [physicalTypeStackPendingCount]

/-- Returning a row keeps the entered count. -/
@[simp] theorem physicalTypeStackEnteredCount_returned
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (row : List (Fin d))
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackEnteredCount
      (physicalTypeStackFrameWithReturned frame row :: rest) =
      physicalTypeStackEnteredCount (frame :: rest) := by
  simp [physicalTypeStackFrameWithReturned]

/-- Returning a row to the top frame keeps the pending count. -/
@[simp] theorem physicalTypeStackPendingCount_returned
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (row : List (Fin d))
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackPendingCount
      (physicalTypeStackFrameWithReturned frame row :: rest) =
      physicalTypeStackPendingCount (frame :: rest) := by
  simp [physicalTypeStackFrameWithReturned]

/-- A fresh child adds no entered frame. -/
@[simp] theorem physicalTypeStackEnteredCount_freshChild
    {d : ℕ} (pre : List (Fin d)) (value : Fin d)
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackEnteredCount
      (freshPhysicalTypeChild pre value :: rest) =
      physicalTypeStackEnteredCount rest := by
  simp [freshPhysicalTypeChild]

/-- Pushing a fresh child adds nothing to the pending count. -/
@[simp] theorem physicalTypeStackPendingCount_freshChild
    {d : ℕ} (pre : List (Fin d)) (value : Fin d)
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackPendingCount
      (freshPhysicalTypeChild pre value :: rest) =
      physicalTypeStackPendingCount rest := by
  simp [freshPhysicalTypeChild]

/-- Entering a frame adds one entered frame. -/
@[simp] theorem physicalTypeStackEnteredCount_enteredFrame
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (nextValues : List (Fin d))
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackEnteredCount
      (physicalTypeStackEnteredFrame frame nextValues :: rest) =
      1 + physicalTypeStackEnteredCount rest := by
  simp [physicalTypeStackEnteredFrame]

/-- Entering a frame adds its next values as pending. -/
@[simp] theorem physicalTypeStackPendingCount_enteredFrame
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (nextValues : List (Fin d))
    (rest : List (PhysicalTypeStackFrame d)) :
    physicalTypeStackPendingCount
      (physicalTypeStackEnteredFrame frame nextValues :: rest) =
      nextValues.length + physicalTypeStackPendingCount rest := by
  simp [physicalTypeStackEnteredFrame]

/-- Consuming one reserve unit dominates at most `d` newly pending
values, provided the stack does not grow. The reserve bound makes
natural subtraction exact at both states. -/
theorem physicalTypeSearchRank_lt_of_reserveIncrease
    {d n : ℕ}
    (before after : PhysicalTypeSearchState d)
    (hafter : physicalTypeSearchReserve after ≤
      physicalTypeSearchReserveLimit d n)
    (hreserve : physicalTypeSearchReserve after =
      physicalTypeSearchReserve before + 1)
    (hpending : physicalTypeStackPendingCount after.1.1 ≤
      physicalTypeStackPendingCount before.1.1 + d)
    (hstack : after.1.1.length ≤ before.1.1.length) :
    physicalTypeSearchRank d n after <
      physicalTypeSearchRank d n before := by
  have hgap :
      physicalTypeSearchReserveLimit d n -
          physicalTypeSearchReserve before =
        (physicalTypeSearchReserveLimit d n -
          physicalTypeSearchReserve after) + 1 := by
    omega
  unfold physicalTypeSearchRank
  rw [hgap, Nat.mul_add]
  omega

/-- When the reserve does not change, any strict decrease in the
pending/depth subpotential decreases the complete rank. -/
theorem physicalTypeSearchRank_lt_of_pendingDepth
    {d n : ℕ}
    (before after : PhysicalTypeSearchState d)
    (hreserve : physicalTypeSearchReserve after =
      physicalTypeSearchReserve before)
    (hwork : 2 * physicalTypeStackPendingCount after.1.1 +
      after.1.1.length <
        2 * physicalTypeStackPendingCount before.1.1 +
          before.1.1.length) :
    physicalTypeSearchRank d n after <
      physicalTypeSearchRank d n before := by
  unfold physicalTypeSearchRank
  rw [hreserve]
  omega

end SymPlGH.Problem.CaiChen
