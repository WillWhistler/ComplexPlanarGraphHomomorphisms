module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFresh

/-!
# Strict prefix lengths down an aligned physical type stack

Every active child prefix has exactly one more value than its
parent's prefix. Consequently all lower frames have strictly shorter
prefixes than the top. This fact keeps a parent's entered miss fresh
when a completed child inserts a type at a deeper cache level.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Each lower frame has a strictly shorter prefix than the frame
immediately above the whole tail. -/
def ArePhysicalStackPrefixesDescending
    {d : ℕ} :
    List (PhysicalTypeStackFrame d) → Prop
  | [] => True
  | frame :: rest =>
      (∀ lower ∈ rest,
        lower.2.1.length <
          frame.2.1.length) ∧
      ArePhysicalStackPrefixesDescending rest

/-- An aligned parent with an active child is necessarily entered,
and the child prefix has one more value. -/
theorem alignedPhysicalTypeFrame_active_length
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (childPre : List (Fin d))
    (parent : PhysicalTypeStackFrame d)
    (haligned : IsAlignedPhysicalTypeFrame
      support label nextValues
        (some childPre) parent) :
    parent.2.1.length < childPre.length := by
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedPhysicalTypeFrame,
          h] at haligned
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at haligned
  obtain ⟨_, activeValues, _,
    hactive, _, _⟩ := haligned
  obtain ⟨value, hprefix, _⟩ :=
    activePhysicalChild_some_value
      parent.2.1 childPre
        activeValues hactive
  rw [hprefix]
  simp

/-- The global alignment invariant forces all prefix lengths to
decrease strictly down the top-first stack. -/
theorem alignedPhysicalTypeStackFrom_descending
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStackFrom
      support label nextValues active stack) :
    ArePhysicalStackPrefixesDescending stack := by
  induction stack generalizing active with
  | nil => trivial
  | cons top rest ih =>
      have htail : IsAlignedPhysicalTypeStackFrom
          support label nextValues
            (some top.2.1) rest :=
        haligned.2
      have hdescTail :=
        ih (some top.2.1) htail
      constructor
      · intro lower hlower
        cases rest with
        | nil => cases hlower
        | cons parent tail =>
            have hparent :
                parent.2.1.length <
                  top.2.1.length :=
              alignedPhysicalTypeFrame_active_length
                support label nextValues
                top.2.1 parent htail.1
            rcases List.mem_cons.mp hlower with
              heq | hrest
            · subst lower
              exact hparent
            · exact lt_trans
                (hdescTail.1 lower hrest)
                hparent
      · exact hdescTail

/-- In an aligned top-first stack, every frame below the current
top has a smaller cache level. -/
theorem alignedPhysicalTypeStack_lower_length
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (lower : PhysicalTypeStackFrame d)
    (hlower : lower ∈ rest) :
    lower.2.1.length < top.2.1.length :=
  (alignedPhysicalTypeStackFrom_descending
    support label nextValues none
      (top :: rest) haligned).1
        lower hlower

end SymPlGH.Problem.CaiChen
