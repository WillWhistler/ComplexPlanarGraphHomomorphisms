module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAlignment

/-!
# Alignment across one physical child push

The pending-value scheduler moves one next value from the current
parent's pending list into a newly active child prefix. It leaves the
already returned type rows unchanged. The global alignment invariant
records that value as the one in-flight child of its parent.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- A source-paid child scheduling action preserves the semantic
alignment of pending values, the active child, and returned type
rows. The current parent must be entered and have a pending value. -/
theorem physicalTypeStackScheduleChildProgram_preserves_alignment
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (default : Fin d)
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues (top :: rest))
    (hentered : top.1 = true)
    (value : Fin d)
    (remaining : List (Fin d))
    (hpending : top.2.2.1 =
      value :: remaining) :
    IsAlignedPhysicalTypeStack support label
      nextValues
        ((physicalTypeStackScheduleChildProgram
          d default).run (top :: rest)).2 := by
  change IsAlignedPhysicalTypeFrame
      support label nextValues none top ∧
    IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some top.2.1) rest at haligned
  obtain ⟨htop, hrest⟩ := haligned
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at htop
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, hrows⟩ :=
    htop
  have hactiveEmpty :=
    activePhysicalChild_none_values
      top.2.1 activeValues hactive
  rw [hactiveEmpty, hpending] at hnext
  simp only [List.append_nil] at hnext
  rw [physicalTypeStackScheduleChildProgram_run]
  simp only [hpending]
  change IsAlignedPhysicalTypeFrame
      support label nextValues none
        (freshPhysicalTypeChild
          top.2.1 value) ∧
    IsAlignedPhysicalTypeFrame
      support label nextValues
        (some (freshPhysicalTypeChild
          top.2.1 value).2.1)
        (top.1,
          (top.2.1,
            (remaining, top.2.2.2))) ∧
    IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some top.2.1) rest
  refine ⟨?_, ?_, hrest⟩
  · simp [IsAlignedPhysicalTypeFrame,
      freshPhysicalTypeChild]
  · simp only [IsAlignedPhysicalTypeFrame,
      hentered, ↓reduceIte]
    refine ⟨processed, [value], hcount,
      ?_, ?_, hrows⟩
    · exact Or.inr
        ⟨value, rfl, rfl⟩
    · simpa [freshPhysicalTypeChild,
        List.append_assoc] using hnext

end SymPlGH.Problem.CaiChen
