module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchInvariantFold

/-!
# Polynomial rank for physical type-search termination

A live nonterminal miss reserves one future cache insertion. Count
cached rows and entered frames together; a finalization trades one
entered frame for one cached row. Charge each remaining pending
value two units and each stack frame one unit. With coefficient
`2d+2`, entering a frame decreases the rank even if its scanner
prints all `d` next values. The simple reserve envelope uses the
faithful cache capacity plus the bounded stack length.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Number of entered frames still awaiting finalization. -/
def physicalTypeStackEnteredCount
    {d : ℕ}
    (stack : List (PhysicalTypeStackFrame d)) : ℕ :=
  stack.countP (fun frame => frame.1)

/-- Total number of pending child values in all active frames. -/
def physicalTypeStackPendingCount
    {d : ℕ}
    (stack : List (PhysicalTypeStackFrame d)) : ℕ :=
  (stack.map fun frame =>
    frame.2.2.1.length).sum

/-- Cached rows plus live entered frames. Each unit is charged to
one genuine cache insertion, whether completed or still active. -/
def physicalTypeSearchReserve
    {d : ℕ}
    (state : PhysicalTypeSearchState d) : ℕ :=
  state.1.2.flatten.length +
    physicalTypeStackEnteredCount state.1.1

/-- A fixed-domain polynomial reserve ceiling. Its extra `n+1`
slots pay for live stack frames without needing a distinctness
argument between active levels. -/
def physicalTypeSearchReserveLimit
    (d n : ℕ) : ℕ :=
  (n + 1) * (d + 1)

/-- The numeric potential used for controller termination. -/
def physicalTypeSearchRank
    (d n : ℕ)
    (state : PhysicalTypeSearchState d) : ℕ :=
  (2 * d + 2) *
      (physicalTypeSearchReserveLimit d n -
        physicalTypeSearchReserve state) +
    2 * physicalTypeStackPendingCount
      state.1.1 +
    state.1.1.length

/-- Faithful cache capacity and bounded stack length keep the
reserve below its explicit polynomial ceiling. -/
theorem physicalTypeSearchReserve_le_limit
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (state : PhysicalTypeSearchState d)
    (hcache : IsFaithfulPhysicalTypeCache
      support label state.1.2)
    (hstack : IsBoundedPhysicalTypeStack
      d n state.1.1) :
    physicalTypeSearchReserve state ≤
      physicalTypeSearchReserveLimit d n := by
  have hcacheCount :=
    faithfulPhysicalTypeCache_total_rows_le
      support label hpartition
        state.1.2 hcache
  have hentered :
      physicalTypeStackEnteredCount
        state.1.1 ≤ state.1.1.length := by
    exact List.countP_le_length
  have hstackCount := hstack.1
  have hlimit :
      physicalTypeSearchReserveLimit d n =
        (n + 1) * d + (n + 1) := by
    unfold physicalTypeSearchReserveLimit
    ring
  simp only [physicalTypeSearchReserve,
    hlimit]
  omega

/-- The source-built root state starts at the exact rank used by
the action-budget proof. -/
theorem physicalTypeSearchRank_root
    (d n : ℕ) :
    physicalTypeSearchRank d n
      (([physicalTypeRootFrame d],
          emptyPhysicalTypeCache d n),
        []) =
      (2 * d + 2) *
        physicalTypeSearchReserveLimit d n +
          1 := by
  simp [physicalTypeSearchRank,
    physicalTypeSearchReserve,
    physicalTypeSearchReserveLimit,
    physicalTypeStackEnteredCount,
    physicalTypeStackPendingCount,
    physicalTypeRootFrame,
    emptyPhysicalTypeCache]

end SymPlGH.Problem.CaiChen
