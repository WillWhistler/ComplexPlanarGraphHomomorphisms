module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRows

/-!
# Cached-row invariant across child scheduling

The consume-and-push action leaves all returned child rows in their
original parent frames. A new child starts unentered and has no
returned rows. Thus the cached-row invariant persists without any
change to the physical cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

/-- Scheduling one child preserves the invariant that every already
returned child row is represented in the current cache. -/
theorem physicalTypeStackScheduleChildProgram_preserves_cachedRows
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (default : Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache stack) :
    ArePhysicalReturnedRowsCached (n := n)
      cache
        ((physicalTypeStackScheduleChildProgram
          d default).run stack).2 := by
  cases stack with
  | nil =>
      simp [physicalTypeStackScheduleChildProgram_run,
        ArePhysicalReturnedRowsCached]
  | cons top rest =>
      cases hpending : top.2.2.1 with
      | nil =>
          simpa [physicalTypeStackScheduleChildProgram_run,
            hpending] using hcached
      | cons value remaining =>
          rw [physicalTypeStackScheduleChildProgram_run]
          simp only [hpending]
          intro frame hframe hentered
          rcases List.mem_cons.mp hframe with
            hchild | hparentOrRest
          · subst frame
            simp [freshPhysicalTypeChild]
              at hentered
          · rcases List.mem_cons.mp
              hparentOrRest with
              hparent | hrest
            · subst frame
              exact hcached top (by simp)
                hentered
            · exact hcached frame
                (by simp [hrest]) hentered

end SymPlGH.Problem.CaiChen
