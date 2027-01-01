module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackEnterFromFrame
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAlignmentPush

/-!
# Nonempty prefix types along the physical type-search stack

Every active stack prefix must have at least one supported complete
extension. This invariant supplies the scanner's semantic premise
without retaining a complete tuple witness in the physical stack.
The source-paid scanner and alignment invariant ensure that each
scheduled child has a nonempty type as well.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- Every physical stack prefix has a nonempty semantic type. -/
def ArePhysicalStackPrefixesNonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  ∀ frame ∈ stack,
    (prefixType support label
      frame.2.1).Nonempty

/-- Replacing an unentered top frame with its entered form does not
change any prefix in the stack. -/
theorem physicalTypeStackEnterProgram_preserves_nonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (frame :: rest))
    (scanned : List (Fin d)) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackEnterProgram d).run
          (frame :: rest, scanned)) := by
  rw [physicalTypeStackEnterProgram_run]
  intro current hcurrent
  rcases List.mem_cons.mp hcurrent with
    htop | hlower
  · subst current
    simpa only [physicalTypeStackEnteredFrame]
      using hnonempty frame (by simp)
  · exact hnonempty current
      (by simp [hlower])

/-- The source-paid frame-entry program preserves nonempty prefix
types, independently of the semantic scanner theorem. -/
theorem physicalTypeStackEnterFromFrameProgram_preserves_nonempty
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (frame :: rest)) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackEnterFromFrameProgram
          d default operation).run
            ((markers, rows),
              frame :: rest)) := by
  simpa only
    [physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
    using
      physicalTypeStackEnterProgram_preserves_nonempty
        support label frame rest hnonempty _

/-- A pending next value of an entered aligned top frame is one of
the source-paid scanner's possible next values. -/
theorem alignedPhysicalTypeStack_pending_mem_scanner
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: rest))
    (hentered : frame.1 = true)
    (value : Fin d)
    (remaining : List (Fin d))
    (hpending : frame.2.2.1 =
      value :: remaining) :
    value ∈ nextValues frame.2.1 := by
  have hframe := haligned.1
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at hframe
  obtain ⟨processed, activeValues,
    _, _, hnext, _⟩ := hframe
  rw [hpending] at hnext
  rw [hnext]
  simp

/-- Scheduling one physical child preserves nonempty prefix types.
This uses only the source-paid scanner theorem, a supplied Mal'tsev
frame, and the maintained alignment/support invariants. -/
theorem physicalTypeStackScheduleChildProgram_preserves_nonempty
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (support : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation support)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame support
      (fun tuple => List.ofFn tuple ∈ rows))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (top :: rest))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (top :: rest))
    (hentered : top.1 = true)
    (hprefix : top.2.1.length < n) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackScheduleChildProgram
          d default).run
            (top :: rest)).2 := by
  cases hpending : top.2.2.1 with
  | nil =>
      simpa [physicalTypeStackScheduleChildProgram_run,
        hpending] using hnonempty
  | cons value remaining =>
      have hvalue : value ∈
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), top.2.1) :=
        alignedPhysicalTypeStack_pending_mem_scanner
          support label _ top rest haligned
            hentered value remaining hpending
      have hchild :
          (prefixType support label
            (top.2.1 ++ [value])).Nonempty :=
        (physicalPinnedNextValuesProgram_childTypes_of_nonempty
          default operation hmalTsev support
          hpreserves label markers hlen rows
          hrows hframe top.2.1 hprefix
          (hnonempty top (by simp)) value).1
            hvalue
      rw [physicalTypeStackScheduleChildProgram_run]
      simp only [hpending]
      intro current hcurrent
      rcases List.mem_cons.mp hcurrent with
        hnew | htail
      · subst current
        simpa only [freshPhysicalTypeChild]
          using hchild
      · rcases List.mem_cons.mp htail with
          hparent | hrest
        · subst current
          exact hnonempty top (by simp)
        · exact hnonempty current
            (by simp [hrest])

/-- Passing a row to a parent changes only its returned-row list,
not any stack prefix. -/
theorem physicalTypeStackReturnProgram_preserves_nonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label stack) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackReturnProgram d).run
          (stack, row)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        ArePhysicalStackPrefixesNonempty]
  | cons parent rest =>
      rw [physicalTypeStackReturnProgram_run]
      intro current hcurrent
      rcases List.mem_cons.mp hcurrent with
        hparent | hrest
      · subst current
        simpa only
          [physicalTypeStackFrameWithReturned]
          using hnonempty parent (by simp)
      · exact hnonempty current
          (by simp [hrest])

/-- Popping one current call and returning its row preserves
nonempty prefix types in the remaining stack. -/
theorem physicalTypeStackPopReturnProgram_preserves_nonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label stack) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackPopReturnProgram
          d).run (stack, row)) := by
  have htail : ArePhysicalStackPrefixesNonempty
      support label (stack.drop 1) := by
    intro frame hframe
    cases stack with
    | nil => cases hframe
    | cons child rest =>
        have hframeRest : frame ∈ rest := by
          simpa using hframe
        exact hnonempty frame
          (by simp [hframeRest])
  rw [physicalTypeStackPopReturnProgram_run]
  exact physicalTypeStackReturnProgram_preserves_nonempty
    support label (stack.drop 1) row htail

/-- Finalizing an exhausted nonterminal frame preserves nonempty
prefix types in the remaining physical stack. -/
theorem physicalTypeStackFinalizeProgram_preserves_nonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (frame :: rest)) :
    ArePhysicalStackPrefixesNonempty
      support label
        ((physicalTypeStackFinalizeProgram d).run
          (frame :: rest, cache)).2.1 := by
  simpa [physicalTypeStackFinalizeProgram_run,
    physicalTypeStackPopReturnProgram_run]
    using
      physicalTypeStackPopReturnProgram_preserves_nonempty
        support label (frame :: rest)
          ((typeUnionProgram d).run
            frame.2.2.2) hnonempty

end SymPlGH.Problem.CaiChen
