module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAlignmentPush

/-!
# Alignment across one physical child return

The child prefix identifies the value that was in flight for its
parent. Returning an exact child type row appends that value to the
parent's processed segment and appends its matching row to the
parent's physical child-row list. The remaining values and all lower
stack frames retain their alignment.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- A source-paid pop-and-return action preserves the global
value-to-row alignment, provided the returned row is the exact type
of the active child prefix. -/
theorem physicalTypeStackPopReturnProgram_preserves_alignment
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (child :: parent :: rest))
    (row : List (Fin d))
    (hrow : row.toFinset =
      prefixType support label child.2.1) :
    IsAlignedPhysicalTypeStack
      support label nextValues
        ((physicalTypeStackPopReturnProgram
          d).run
            (child :: parent :: rest,
              row)) := by
  change IsAlignedPhysicalTypeFrame
      support label nextValues none child ∧
    IsAlignedPhysicalTypeFrame
      support label nextValues
        (some child.2.1) parent ∧
    IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some parent.2.1) rest
      at haligned
  obtain ⟨_, hparent, hrest⟩ := haligned
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedPhysicalTypeFrame,
          h] at hparent
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, hrows⟩ :=
    hparent
  obtain ⟨value, hchildPrefix,
    hactiveValues⟩ :=
    activePhysicalChild_some_value
      parent.2.1 child.2.1
      activeValues hactive
  have hrow' : row.toFinset =
      prefixType support label
        (parent.2.1 ++ [value]) := by
    rw [← hchildPrefix]
    exact hrow
  rw [hactiveValues] at hnext
  rw [physicalTypeStackPopReturnProgram_run,
    physicalTypeStackReturnProgram_run]
  change IsAlignedPhysicalTypeFrame
      support label nextValues none
        (physicalTypeStackFrameWithReturned
          parent row) ∧
    IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some parent.2.1) rest
  refine ⟨?_, hrest⟩
  simp only [IsAlignedPhysicalTypeFrame,
    physicalTypeStackFrameWithReturned,
    hentered, ↓reduceIte]
  refine ⟨processed ++ [value], [],
    ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append,
      List.length_singleton]
    omega
  · exact Or.inl ⟨rfl, rfl⟩
  · simpa only [List.append_nil,
      List.append_assoc] using hnext
  · exact List.rel_append hrows
      (List.Forall₂.cons hrow'
        List.Forall₂.nil)

end SymPlGH.Problem.CaiChen
