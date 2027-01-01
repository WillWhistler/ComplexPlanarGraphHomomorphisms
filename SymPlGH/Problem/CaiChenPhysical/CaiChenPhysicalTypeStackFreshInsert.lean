module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackDescending
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackTerminalReturn

/-!
# Fresh entered ancestors under a deeper cache insertion

When the current top call finishes a genuine miss, its new type is
inserted at the top prefix level. Every entered ancestor has a
strictly shorter prefix by stack alignment, so the inserted row does
not affect any ancestor's cache level. After popping and returning
the row, all remaining entered frames stay fresh.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Inserting at an aligned top frame's level leaves every lower
entered frame fresh. -/
theorem insertPhysicalTypeProgram_preserves_fresh_lower
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (cache : List (List (List (Fin d))))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (top :: rest))
    (hindex : top.2.1.length <
      cache.length)
    (row : List (Fin d)) :
    ArePhysicalEnteredFramesFresh
      support label
        ((insertPhysicalTypeProgram d).run
          ((top.2.1.length, row), cache))
        rest := by
  intro frame hframe hentered
    typeSet hknown
  have hlt : frame.2.1.length <
      top.2.1.length :=
    alignedPhysicalTypeStack_lower_length
      support label nextValues top rest
        haligned frame hframe
  have hne : frame.2.1.length ≠
      top.2.1.length := Nat.ne_of_lt hlt
  rw [physicalKnownTypesAt_insert_eq
    cache top.2.1.length hindex row
      frame.2.1.length,
    ite_eq_right hne] at hknown
  exact hfresh frame
    (by simp [hframe]) hentered
      typeSet hknown

/-- Insert a new top-level row, pop that top frame, and pass the
row to its parent; all entered ancestors remain fresh. -/
theorem physicalTypeStackPopReturnAfterInsert_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (cache : List (List (List (Fin d))))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (top :: rest))
    (hindex : top.2.1.length <
      cache.length)
    (row : List (Fin d)) :
    ArePhysicalEnteredFramesFresh
      support label
        ((insertPhysicalTypeProgram d).run
          ((top.2.1.length, row), cache))
        ((physicalTypeStackPopReturnProgram
          d).run (top :: rest, row)) := by
  have hlower :=
    insertPhysicalTypeProgram_preserves_fresh_lower
      support label nextValues top rest
      haligned cache hfresh hindex row
  simpa [physicalTypeStackPopReturnProgram_run]
    using
      physicalTypeStackReturnProgram_preserves_fresh
        support label
        ((insertPhysicalTypeProgram d).run
          ((top.2.1.length, row), cache))
        rest row hlower

/-- Nonterminal finalization preserves all still-entered ancestor
misses because it inserts only at the popped frame's level. -/
theorem physicalTypeStackFinalizeProgram_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (cache : List (List (List (Fin d))))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (top :: rest))
    (hindex : top.2.1.length <
      cache.length) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (top :: rest, cache)
    ArePhysicalEnteredFramesFresh
      support label result.2.2
        result.2.1 := by
  simpa [physicalTypeStackFinalizeProgram_run,
    physicalTypeStackPopReturnProgram_run]
    using
      physicalTypeStackPopReturnAfterInsert_preserves_fresh
        support label nextValues top rest
        haligned cache hfresh hindex
        ((typeUnionProgram d).run
          top.2.2.2)

/-- A terminal miss update likewise preserves the freshness of
every still-entered ancestor. Its cache insertion occurs only at
the current child's prefix level. -/
theorem physicalTypeStackTerminalReturnProgram_preserves_fresh
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hpre : pre = top.2.1)
    (nextValues : List (Fin d) → List (Fin d))
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        nextValues (top :: rest))
    (cache : List (List (List (Fin d))))
    (hfresh : ArePhysicalEnteredFramesFresh
      (support context) (label context)
        cache (top :: rest))
    (hindex : pre.length < cache.length) :
    let result :=
      (physicalTypeStackTerminalReturnProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((context, ((markers, rows), pre)),
              cache),
            top :: rest)
    ArePhysicalEnteredFramesFresh
      (support context) (label context)
        result.2.2 result.2.1 := by
  subst pre
  let terminal :=
    (physicalTerminalUpdateProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows),
            top.2.1)), cache)
  have hterminalCache : terminal.2 =
      (insertPhysicalTypeProgram d).run
        ((top.2.1.length,
            terminal.1.2), cache) := by
    simp [terminal,
      physicalTerminalUpdateProgram_run]
  have hfreshUpdated :=
    physicalTypeStackPopReturnAfterInsert_preserves_fresh
      (support context) (label context)
      nextValues top rest haligned
      cache hfresh hindex terminal.1.2
  rw [← hterminalCache] at hfreshUpdated
  simpa only
    [physicalTypeStackTerminalReturnProgram_run]
    using hfreshUpdated

end SymPlGH.Problem.CaiChen
