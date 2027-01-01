module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackSupported
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRowsReturn

/-!
# Fresh entered misses in the physical type-search stack

An entered nonterminal frame represents a cache miss that has not yet
been inserted. Its prefix type is disjoint from every type currently
stored at that same level. The stack actions that do not change the
cache preserve this invariant. Cache insertions at deeper levels will
be handled separately using strict stack-prefix lengths.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Every entered stack frame has a prefix type disjoint from all
cached types at its own prefix level. -/
def ArePhysicalEnteredFramesFresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  ∀ frame ∈ stack,
    frame.1 = true →
      ∀ typeSet ∈ physicalKnownTypesAt
        cache frame.2.1.length,
        Disjoint
          (prefixType support label
            frame.2.1) typeSet

/-- Entering a new missed top frame preserves freshness when its
miss disjointness is established by the source-paid query. -/
theorem physicalTypeStackEnterProgram_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (frame :: rest))
    (htopFresh : ∀ typeSet ∈
      physicalKnownTypesAt
        cache frame.2.1.length,
      Disjoint
        (prefixType support label
          frame.2.1) typeSet)
    (scanned : List (Fin d)) :
    ArePhysicalEnteredFramesFresh
      support label cache
        ((physicalTypeStackEnterProgram d).run
          (frame :: rest, scanned)) := by
  rw [physicalTypeStackEnterProgram_run]
  intro current hcurrent hentered typeSet hknown
  rcases List.mem_cons.mp hcurrent with
    htop | hlower
  · subst current
    simpa only [physicalTypeStackEnteredFrame]
      using htopFresh typeSet hknown
  · exact hfresh current
      (by simp [hlower]) hentered
        typeSet hknown

/-- Pushing a fresh, unentered child changes no cached type and
does not change the prefix or entered flag of any older frame. -/
theorem physicalTypeStackScheduleChildProgram_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (default : Fin d)
    (cache : List (List (List (Fin d))))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (top :: rest)) :
    ArePhysicalEnteredFramesFresh
      support label cache
        ((physicalTypeStackScheduleChildProgram
          d default).run (top :: rest)).2 := by
  cases hpending : top.2.2.1 with
  | nil =>
      simpa [physicalTypeStackScheduleChildProgram_run,
        hpending] using hfresh
  | cons value remaining =>
      rw [physicalTypeStackScheduleChildProgram_run]
      simp only [hpending]
      intro current hcurrent hentered
        typeSet hknown
      rcases List.mem_cons.mp hcurrent with
        hchild | htail
      · subst current
        simp [freshPhysicalTypeChild] at hentered
      · rcases List.mem_cons.mp htail with
          hparent | hlower
        · subst current
          exact hfresh top (by simp)
            hentered typeSet hknown
        · exact hfresh current
            (by simp [hlower]) hentered
              typeSet hknown

/-- Returning a row to the parent changes no prefix or entered
flag, so all previously fresh frames remain fresh. -/
theorem physicalTypeStackReturnProgram_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache stack) :
    ArePhysicalEnteredFramesFresh
      support label cache
        ((physicalTypeStackReturnProgram d).run
          (stack, row)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        ArePhysicalEnteredFramesFresh]
  | cons parent rest =>
      rw [physicalTypeStackReturnProgram_run]
      intro current hcurrent hentered
        typeSet hknown
      rcases List.mem_cons.mp hcurrent with
        hparent | hlower
      · subst current
        exact hfresh parent (by simp)
          (by simpa only
            [physicalTypeStackFrameWithReturned]
            using hentered) typeSet
          (by simpa only
            [physicalTypeStackFrameWithReturned]
            using hknown)
      · exact hfresh current
          (by simp [hlower]) hentered
            typeSet hknown

/-- A pop-and-return removes the current frame and changes no
remaining prefix or entered flag. -/
theorem physicalTypeStackPopReturnProgram_preserves_fresh
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache stack) :
    ArePhysicalEnteredFramesFresh
      support label cache
        ((physicalTypeStackPopReturnProgram
          d).run (stack, row)) := by
  have htail : ArePhysicalEnteredFramesFresh
      support label cache
        (stack.drop 1) := by
    intro frame hframe hentered
      typeSet hknown
    cases stack with
    | nil => cases hframe
    | cons child rest =>
        have hframeRest : frame ∈ rest := by
          simpa using hframe
        exact hfresh frame
          (by simp [hframeRest]) hentered
          typeSet hknown
  rw [physicalTypeStackPopReturnProgram_run]
  exact physicalTypeStackReturnProgram_preserves_fresh
    support label cache (stack.drop 1)
      row htail

end SymPlGH.Problem.CaiChen
