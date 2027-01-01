module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderStepPrinter

/-!
# Actual copy-tree step matching the costed fork writer

The positive-head version of the physical fixed-fork join is kept as an
actual palette boundary. Its complete code is printed by the uniform
standard-TM2 step, and its tensor is the direct Boolean copy
contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- The all-`true` word of length `a + 1` is the all-`true` word of length `a` with `true`
    appended. -/
theorem booleanTrueWord_snoc (a : ℕ) :
    (fun _ : Fin (a + 1) => true) =
      Fin.snoc (fun _ : Fin a => true) true := by
  funext index
  simp [Fin.snoc]

/-- Appending two all-true words gives an all-true word. -/
theorem booleanTrueWord_append (a : ℕ) :
    Fin.append (fun _ : Fin a => true) (fun _ : Fin 2 => true) =
      (fun _ : Fin (a + 2) => true) := by
  funext index
  simp [Fin.append, Fin.addCases]

private theorem relabelColour_gadget
    {n : ℕ} {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

/-- One actual planar fork extension with a positive head and two
surviving outputs. The first `a` ports retain their cyclic order. -/
def printedCopyStep (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (a + 2) => true) :=
  (lastFirstPositiveNegativeJoin ha palette
    (fun _ : Fin a => true) (fun _ : Fin 2 => true)
    (old.relabelColour (booleanTrueWord_snoc a))
    ((resource.forkBoundary palette).relabelColour
      booleanForkWord_eq_cons)).relabelColour
        (booleanTrueWord_append a)

/-- The machine writes the complete labelled code of this actual
copy-tree step, for every source head length at least one. -/
theorem spiderStepRawProgram_encode_printed
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    (anyWidthGadgetBitEncoding signatureEncoding).encode
      ((spiderStepRawProgram palette resource signatureEncoding).run
        ⟨⟨a + 1, old.gadget⟩, Nat.zero_lt_succ a⟩) =
      (rawBackedBitEncoding signatureEncoding).encode
        (printedCopyStep palette resource a ha old).gadget := by
  have h := spiderStepRawProgram_encode_positiveHead palette resource
    a ha (fun _ : Fin a => true)
    (old.relabelColour (booleanTrueWord_snoc a)) signatureEncoding
  rw [relabelColour_gadget] at h
  unfold printedCopyStep
  rw [relabelColour_gadget]
  exact h

/-- The actual printed step contracts the old last state with the
fork input. -/
theorem printedCopyStep_value
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true))
    (left : Fin a → Fin 2) (right : Fin 2 → Fin 2) :
    (printedCopyStep palette resource a ha old).sourceValue
        (Fin.append left right) =
      ∑ x : Fin 2,
        old.sourceValue (Fin.snoc left x) *
          (resource.forkBoundary palette).sourceValue
            (Fin.cons x right) := by
  unfold printedCopyStep
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    lastFirstPositiveNegativeJoin_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]

/-- The fork selects the old last state exactly when its two new
outputs agree. -/
theorem printedCopyStep_value_selected
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true))
    (left : Fin a → Fin 2) (right : Fin 2 → Fin 2) :
    (printedCopyStep palette resource a ha old).sourceValue
        (Fin.append left right) =
      if right 0 = right 1 then
        old.sourceValue (Fin.snoc left (right 0))
      else 0 := by
  rw [printedCopyStep_value]
  have hfork (x : Fin 2) :
      (resource.forkBoundary palette).sourceValue (Fin.cons x right) =
        if x = right 0 ∧ right 0 = right 1 then 1 else 0 := by
    have htuple : Fin.cons x right = ![x, right 0, right 1] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple]
    exact resource.forkBoundary_value palette x (right 0) (right 1)
  simp_rw [hfork]
  by_cases h : right 0 = right 1
  · simp [h]
  · simp [h]

private theorem allSame_snoc_iff (a : ℕ)
    (left : Fin a → Fin 2) (x : Fin 2) :
    (∀ i : Fin (a + 1),
      (Fin.snoc left x : Fin (a + 1) → Fin 2) i =
        (Fin.snoc left x : Fin (a + 1) → Fin 2) (Fin.last a)) ↔
      ∀ i : Fin a, left i = x := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, eq_self_iff_true,
    and_true]

private theorem allSame_append_two_iff (a : ℕ)
    (left : Fin a → Fin 2) (right : Fin 2 → Fin 2) :
    (∀ i : Fin (a + 2),
      (Fin.append left right) i =
        (Fin.append left right) (Fin.last (a + 1))) ↔
      (∀ i : Fin a, left i = right 1) ∧ right 0 = right 1 := by
  have hlast : (Fin.append left right) (Fin.last (a + 1)) = right 1 := by
    have hindex : Fin.last (a + 1) = Fin.natAdd a (1 : Fin 2) := Fin.ext rfl
    rw [hindex, Fin.append_right]
  simp only [hlast, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]
  constructor
  · intro h
    exact ⟨h.1, h.2 0⟩
  · rintro ⟨hleft, hright⟩
    refine ⟨hleft, ?_⟩
    intro j
    fin_cases j
    · exact hright
    · rfl

/-- An actual printed fork step preserves the Boolean equality tensor
whenever its old actual boundary has that tensor. -/
theorem printedCopyStep_equal_value
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true))
    (hOld : ∀ oldAssignment : Fin (a + 1) → Fin 2,
      old.sourceValue oldAssignment =
        if ∀ i, oldAssignment i = oldAssignment (Fin.last a)
        then 1 else 0)
    (left : Fin a → Fin 2) (right : Fin 2 → Fin 2) :
    (printedCopyStep palette resource a ha old).sourceValue
        (Fin.append left right) =
      if ∀ i : Fin (a + 2),
          (Fin.append left right) i =
            (Fin.append left right) (Fin.last (a + 1))
      then 1 else 0 := by
  rw [printedCopyStep_value_selected]
  rw [hOld]
  simp only [allSame_snoc_iff, allSame_append_two_iff]
  by_cases hright : right 0 = right 1
  · simp [hright]
  · simp [hright]

/-- The equality tensor law holds on every assignment, independently
of the split used in the contraction proof. -/
theorem printedCopyStep_equal_value_all
    (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true))
    (hOld : ∀ oldAssignment : Fin (a + 1) → Fin 2,
      old.sourceValue oldAssignment =
        if ∀ i, oldAssignment i = oldAssignment (Fin.last a)
        then 1 else 0)
    (assignment : Fin (a + 2) → Fin 2) :
    (printedCopyStep palette resource a ha old).sourceValue assignment =
      if ∀ i : Fin (a + 2),
          assignment i = assignment (Fin.last (a + 1))
      then 1 else 0 := by
  let left : Fin a → Fin 2 :=
    fun i => assignment (Fin.castAdd 2 i)
  let right : Fin 2 → Fin 2 :=
    fun i => assignment (Fin.natAdd a i)
  have hsplit : Fin.append left right = assignment :=
    Fin.append_castAdd_natAdd
  have h := printedCopyStep_equal_value palette resource a ha
    old hOld left right
  simpa only [hsplit] using h

end SymPlGH.Bridge
