module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFreshStack

/-!
# Weighted child-row alignment in the adaptive physical stack

An entered frame splits its scanner values into completed children,
an optional active child, and pending children. Returned rows are
exact weighted-ray types in the current append-only registry. This
invariant does not require a total numeric label for every supported
tuple and does not treat a partial cache row as a complete type.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- One physical frame's scanner partition and exact weighted child
rows, relative to the current ray registry. -/
def IsAlignedAdaptivePhysicalTypeFrame
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (frame : PhysicalTypeStackFrame d) : Prop :=
  if frame.1 then
    ∃ processed activeValues : List (Fin d),
      processed.length = frame.2.2.2.length ∧
      IsActivePhysicalChild frame.2.1 active
        activeValues ∧
      nextValues frame.2.1 =
        processed ++ activeValues ++ frame.2.2.1 ∧
      AreExactAdaptiveChildRows P f registry
        frame.2.1 processed frame.2.2.2
  else
    active = none ∧ frame.2.2.1 = [] ∧
      frame.2.2.2 = []

/-- Top-first weighted alignment links each lower parent frame to
the prefix of the child immediately above it. -/
def IsAlignedAdaptivePhysicalStackFrom
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d)) :
    Option (List (Fin d)) →
      List (PhysicalTypeStackFrame d) → Prop
  | _, [] => True
  | active, frame :: rest =>
      IsAlignedAdaptivePhysicalTypeFrame P f registry
        nextValues active frame ∧
      IsAlignedAdaptivePhysicalStackFrom P f registry
        nextValues (some frame.2.1) rest

/-- The child rows of the adaptive physical stack are aligned with the weighted marginal rows. -/
def IsAlignedAdaptivePhysicalStack
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  IsAlignedAdaptivePhysicalStackFrom P f registry
    nextValues none stack

/-- An exhausted entered top frame has returned one exact weighted
type for every scanner value. This is the alignment premise consumed
by sparse weighted type union. -/
theorem alignedAdaptivePhysicalTypeFrame_final_children
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (haligned : IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none frame) :
    AreExactAdaptiveChildRows P f registry frame.2.1
      (nextValues frame.2.1) frame.2.2.2 := by
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at haligned
  obtain ⟨processed, activeValues, _,
    hactive, hnext, hrows⟩ := haligned
  have hempty := activePhysicalChild_none_values
    frame.2.1 activeValues hactive
  have hnext' : nextValues frame.2.1 =
      processed := by
    simpa [hempty, hpending] using hnext
  rw [hnext']
  exact hrows

/-- Exact returned rows remain exact when later numeric queries
append weighted rays to the same registry. -/
theorem IsAlignedAdaptivePhysicalTypeFrame.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (haligned : IsAlignedAdaptivePhysicalTypeFrame
      P f old nextValues active frame) :
    IsAlignedAdaptivePhysicalTypeFrame P f newer
      nextValues active frame := by
  cases h : frame.1 with
  | true =>
    simp only [IsAlignedAdaptivePhysicalTypeFrame,
      h, ↓reduceIte] at haligned ⊢
    obtain ⟨processed, activeValues, hlen,
      hactive, hnext, hrows⟩ := haligned
    exact ⟨processed, activeValues, hlen,
      hactive, hnext,
      hrows.of_registry_prefix P f old newer
        hprefix frame.2.1 processed
          frame.2.2.2⟩
  | false =>
    simpa [IsAlignedAdaptivePhysicalTypeFrame,
      h] using haligned

/-- Append-only registry growth preserves the entire weighted
physical stack alignment. -/
theorem IsAlignedAdaptivePhysicalStackFrom.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStackFrom
      P f old nextValues active stack) :
    IsAlignedAdaptivePhysicalStackFrom P f newer
      nextValues active stack := by
  induction stack generalizing active with
  | nil => trivial
  | cons frame rest ih =>
      exact ⟨haligned.1.of_registry_prefix
          P f old newer hprefix nextValues active frame,
        ih (some frame.2.1) haligned.2⟩

/-- The unentered root is aligned with the physical scanner for
every registry, including the empty initial registry. -/
theorem physicalTypeRootFrame_alignedAdaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d)) :
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues [physicalTypeRootFrame d] := by
  simp [IsAlignedAdaptivePhysicalStack,
    IsAlignedAdaptivePhysicalStackFrom,
    IsAlignedAdaptivePhysicalTypeFrame,
    physicalTypeRootFrame]

/-- A lower parent with an active child has a strictly shorter
prefix, independently of how the weighted ray is named. -/
theorem alignedAdaptivePhysicalTypeFrame_active_length
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (childPre : List (Fin d))
    (parent : PhysicalTypeStackFrame d)
    (haligned : IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues (some childPre) parent) :
    parent.2.1.length < childPre.length := by
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
      simp [IsAlignedAdaptivePhysicalTypeFrame,
        h] at haligned
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at haligned
  obtain ⟨_, activeValues, _, hactive, _, _⟩ :=
    haligned
  obtain ⟨value, hprefix, _⟩ :=
    activePhysicalChild_some_value parent.2.1
      childPre activeValues hactive
  rw [hprefix]
  simp

/-- Adjacent weighted-aligned frames differ by exactly one prefix
coordinate. -/
theorem alignedAdaptivePhysicalStack_adjacent_length
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues
        (child :: parent :: rest)) :
    child.2.1.length = parent.2.1.length + 1 := by
  have hparent : IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues
        (some child.2.1) parent := haligned.2.1
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedAdaptivePhysicalTypeFrame,
          h] at hparent
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨_, activeValues, _, hactive, _, _⟩ :=
    hparent
  obtain ⟨value, hprefix, _⟩ :=
    activePhysicalChild_some_value parent.2.1
      child.2.1 activeValues hactive
  rw [hprefix]
  simp

/-- A weighted-aligned parent has one free returned-row slot while
its active child is running, since the source scanner is distinct. -/
theorem alignedAdaptivePhysicalStack_parent_room
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues
        (child :: parent :: rest))
    (hnodup : (nextValues parent.2.1).Nodup) :
    parent.2.2.2.length < d := by
  have hparent : IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues
        (some child.2.1) parent := haligned.2.1
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedAdaptivePhysicalTypeFrame,
          h] at hparent
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, _⟩ := hparent
  obtain ⟨value, _, hvalues⟩ :=
    activePhysicalChild_some_value parent.2.1
      child.2.1 activeValues hactive
  have hscannerCount :
      (nextValues parent.2.1).length ≤ d := by
    simpa using hnodup.length_le_card
  rw [hnext, hvalues] at hscannerCount
  simp only [List.length_append,
    List.length_singleton] at hscannerCount
  omega

/-- Weighted alignment supplies the strict stack-prefix descent
used to keep ancestor misses fresh after child insertion. -/
theorem alignedAdaptivePhysicalStackFrom_descending
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues active stack) :
    ArePhysicalStackPrefixesDescending stack := by
  induction stack generalizing active with
  | nil => trivial
  | cons top rest ih =>
      have htail : IsAlignedAdaptivePhysicalStackFrom
          P f registry nextValues
            (some top.2.1) rest := haligned.2
      have hdescTail := ih (some top.2.1) htail
      constructor
      · intro lower hlower
        cases rest with
        | nil => cases hlower
        | cons parent tail =>
            have hparent : parent.2.1.length <
                top.2.1.length :=
              alignedAdaptivePhysicalTypeFrame_active_length
                P f registry nextValues top.2.1
                parent htail.1
            rcases List.mem_cons.mp hlower with
              heq | hrest
            · subst lower
              exact hparent
            · exact lt_trans
                (hdescTail.1 lower hrest) hparent
      · exact hdescTail

/-- Entering a frame records the scanner's entire next-value list
as pending and starts with no returned weighted child rows. -/
theorem physicalTypeStackEnterProgram_preserves_adaptive_alignment
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack P f
      registry nextValues (frame :: rest))
    (scanned : List (Fin d))
    (hscanned : scanned = nextValues frame.2.1) :
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues
        ((physicalTypeStackEnterProgram d).run
          (frame :: rest, scanned)) := by
  have hrest : IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues
        (some frame.2.1) rest := haligned.2
  rw [physicalTypeStackEnterProgram_run]
  change IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none
        (physicalTypeStackEnteredFrame
          frame scanned) ∧
    IsAlignedAdaptivePhysicalStackFrom P f registry
      nextValues (some frame.2.1) rest
  refine ⟨?_, hrest⟩
  simp [IsAlignedAdaptivePhysicalTypeFrame,
    physicalTypeStackEnteredFrame,
    hscanned, AreExactAdaptiveChildRows,
    IsActivePhysicalChild]

/-- Scheduling the next scanner value makes it the active child and
leaves already returned weighted type rows unchanged. -/
theorem physicalTypeStackScheduleChildProgram_preserves_adaptive_alignment
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (default : Fin d)
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack P f
      registry nextValues (top :: rest))
    (hentered : top.1 = true)
    (value : Fin d)
    (remaining : List (Fin d))
    (hpending : top.2.2.1 = value :: remaining) :
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues
        ((physicalTypeStackScheduleChildProgram
          d default).run (top :: rest)).2 := by
  change IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none top ∧
    IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues
        (some top.2.1) rest at haligned
  obtain ⟨htop, hrest⟩ := haligned
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at htop
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, hrows⟩ := htop
  have hactiveEmpty :=
    activePhysicalChild_none_values
      top.2.1 activeValues hactive
  rw [hactiveEmpty, hpending] at hnext
  simp only [List.append_nil] at hnext
  rw [physicalTypeStackScheduleChildProgram_run]
  simp only [hpending]
  change IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none
        (freshPhysicalTypeChild top.2.1 value) ∧
    IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues
        (some (freshPhysicalTypeChild
          top.2.1 value).2.1)
        (top.1,
          (top.2.1,
            (remaining, top.2.2.2))) ∧
    IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues
        (some top.2.1) rest
  refine ⟨?_, ?_, hrest⟩
  · simp [IsAlignedAdaptivePhysicalTypeFrame,
      freshPhysicalTypeChild]
  · simp only [IsAlignedAdaptivePhysicalTypeFrame,
      hentered, ↓reduceIte]
    refine ⟨processed, [value], hcount,
      ?_, ?_, hrows⟩
    · exact Or.inr ⟨value, rfl, rfl⟩
    · simpa [freshPhysicalTypeChild,
        List.append_assoc] using hnext

/-- Returning an exact child type appends the child value and row
to the parent's processed segment. -/
theorem physicalTypeStackPopReturnProgram_preserves_adaptive_alignment
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues
        (child :: parent :: rest))
    (row : List (Fin d))
    (hrow : IsExactAdaptiveTypeRow P f registry
      child.2.1 row) :
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues
        ((physicalTypeStackPopReturnProgram d).run
          (child :: parent :: rest, row)) := by
  change IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none child ∧
    IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues
        (some child.2.1) parent ∧
    IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues
        (some parent.2.1) rest at haligned
  obtain ⟨_, hparent, hrest⟩ := haligned
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
      simp [IsAlignedAdaptivePhysicalTypeFrame,
        h] at hparent
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, hrows⟩ := hparent
  obtain ⟨value, hchildPrefix,
    hactiveValues⟩ :=
    activePhysicalChild_some_value
      parent.2.1 child.2.1
      activeValues hactive
  have hrow' : IsExactAdaptiveTypeRow
      P f registry (parent.2.1 ++ [value]) row := by
    rw [← hchildPrefix]
    exact hrow
  rw [hactiveValues] at hnext
  rw [physicalTypeStackPopReturnProgram_run,
    physicalTypeStackReturnProgram_run]
  change IsAlignedAdaptivePhysicalTypeFrame
      P f registry nextValues none
        (physicalTypeStackFrameWithReturned
          parent row) ∧
    IsAlignedAdaptivePhysicalStackFrom
      P f registry nextValues
        (some parent.2.1) rest
  refine ⟨?_, hrest⟩
  simp only [IsAlignedAdaptivePhysicalTypeFrame,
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

/-- An exact child row can be returned to either a parent or the
empty root continuation. -/
theorem alignedAdaptivePhysicalStack_return_exact_row
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (child : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues (child :: rest))
    (row : List (Fin d))
    (hrow : IsExactAdaptiveTypeRow P f registry
      child.2.1 row) :
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues
        ((physicalTypeStackReturnProgram d).run
          (rest, row)) := by
  cases rest with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        IsAlignedAdaptivePhysicalStack,
        IsAlignedAdaptivePhysicalStackFrom]
  | cons parent tail =>
      simpa [physicalTypeStackPopReturnProgram_run] using
        physicalTypeStackPopReturnProgram_preserves_adaptive_alignment
          P f registry nextValues child parent tail
          haligned row hrow

/-- A final cache insertion does not change weighted child-row
alignment; the exact union row is returned to the active parent. -/
theorem physicalTypeStackFinalizeProgram_preserves_adaptive_alignment
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f registry nextValues (top :: rest))
    (hrow : IsExactAdaptiveTypeRow P f registry
      top.2.1
        ((typeUnionProgram d).run top.2.2.2)) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (top :: rest, cache)
    IsAlignedAdaptivePhysicalStack P f registry
      nextValues result.2.1 := by
  rw [physicalTypeStackFinalizeProgram_run]
  cases rest with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        IsAlignedAdaptivePhysicalStack,
        IsAlignedAdaptivePhysicalStackFrom]
  | cons parent tail =>
      simpa [physicalTypeStackPopReturnProgram_run] using
        physicalTypeStackPopReturnProgram_preserves_adaptive_alignment
          P f registry nextValues top parent tail
          haligned _ hrow

end SymPlGH.Problem.CaiChen
