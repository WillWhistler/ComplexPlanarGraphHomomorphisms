module

public import SymPlGH.Problem.Body.BodyComponentBlocks
public import Mathlib.Data.Finset.Dedup

/-!
# The ordered insertion schedule of a noncrossing component partition

Each nonempty component appears as a single inserted factor.
Removing an innermost factor leaves exactly the surviving order.
The schedule has one constructor for each retained component.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

/-- Restore each nonempty component in a single gap. -/
inductive ComponentBlockSchedule {P J : Type*} (component : P → J) : List P → ℕ → Prop
  | nil : ComponentBlockSchedule component [] 0
  | insert (front block back : List P) (label : J) (nonempty : block ≠ [])
      (same : ∀ p ∈ block, component p = label)
      (outside : ∀ p ∈ front ++ back, component p ≠ label)
      {n : ℕ} (previous : ComponentBlockSchedule component (front ++ back) n) :
      ComponentBlockSchedule component (front ++ block ++ back) (n+1)

namespace RimComponentsNoncrossing

variable {P J : Type*} [DecidableEq J] {component : P → J}

private theorem inserted_labels (front block back : List P) (label : J) (live : block ≠ [])
    (same : ∀ p ∈ block, component p = label) :
    ((front ++ block ++ back).map component).toFinset =
      Insert.insert label ((front ++ back).map component).toFinset := by
  have named : ∃ p, p ∈ block := by
    cases block with
    | nil => exact (live rfl).elim
    | cons p rest => exact ⟨p,List.mem_cons_self ..⟩
  obtain ⟨p,atBlock⟩ := named
  ext j
  simp only [List.mem_toFinset,List.mem_map,List.mem_append,Finset.mem_insert]
  constructor
  · rintro ⟨q,(old | here) | later,read⟩
    · exact Or.inr ⟨q,Or.inl old,read⟩
    · exact Or.inl (read.symm.trans (same q here))
    · exact Or.inr ⟨q,Or.inr later,read⟩
  · rintro (rfl | ⟨q,old | later,read⟩)
    · exact ⟨p,Or.inl (Or.inr atBlock),same p atBlock⟩
    · exact ⟨q,Or.inl (Or.inl old),read⟩
    · exact ⟨q,Or.inr later,read⟩

end RimComponentsNoncrossing

namespace ComponentBlockSchedule

/-- Every valid block schedule has one step per original represented label. -/
theorem count_eq_card {P J : Type*} [DecidableEq J] {component : P → J}
    {word : List P} {n : ℕ} (schedule : ComponentBlockSchedule component word n) :
    n = (word.map component).toFinset.card := by
  induction schedule with
  | nil => rfl
  | insert front block back label live same outside previous ih =>
    have fresh : label ∉ ((front ++ back).map component).toFinset := by
      intro seen
      obtain ⟨p,atPort,read⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
      exact outside p atPort read
    rw [RimComponentsNoncrossing.inserted_labels front block back label live same,
      Finset.card_insert_of_notMem fresh,← ih]

end ComponentBlockSchedule

end PlanarHom.MultiGraph
