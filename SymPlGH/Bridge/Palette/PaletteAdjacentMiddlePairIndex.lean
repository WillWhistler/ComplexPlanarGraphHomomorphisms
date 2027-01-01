module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningFirst

/-!
# Canonical survivor order for a middle adjacent pair

Deleting consecutive positions `a,a+1` from an ordered boundary
leaves the first `a` positions unchanged and shifts all subsequent
positions down by two. This is the finite-index law needed to insert a
physical equality strand into the middle of an arbitrary context.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Encoding.FinRemoval

/-- The position `a`. -/
def middlePairFirst (a b : ℕ) : Fin ((a + b) + 2) :=
  ⟨a, by omega⟩

/-- The position `a + 1`. -/
def middlePairSecond (a b : ℕ) : Fin ((a + b) + 2) :=
  ⟨a + 1, by omega⟩

/-- The two ports of a middle adjacent pair are distinct. -/
theorem middlePair_distinct (a b : ℕ) :
    middlePairFirst a b ≠ middlePairSecond a b := by
  intro h
  have hv := congrArg Fin.val h
  simp [middlePairFirst, middlePairSecond] at hv

private theorem middlePair_afterRemovingFirst
    (a b : ℕ) :
    afterRemovingFirst (middlePairFirst a b)
      (middlePairSecond a b) (middlePair_distinct a b) =
        ⟨a, by omega⟩ := by
  apply (finSuccAboveEquiv (middlePairFirst a b)).injective
  simp only [afterRemovingFirst, Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [finSuccAboveEquiv_apply]
  apply Fin.ext
  change (middlePairSecond a b).val =
    ((middlePairFirst a b).succAbove ⟨a, by omega⟩).val
  have hle : middlePairFirst a b ≤
      Fin.castSucc (⟨a, by omega⟩ : Fin ((a + b) + 1)) := by
    apply Fin.le_def.mpr
    rfl
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  rfl

/-- Canonical two-deletion survivor expansion is piecewise the
identity or a shift by two. -/
theorem middlePair_survivor_val
    (a b : ℕ) (i : Fin (a + b)) :
    ((removeTwoEquivOfDistinct
      (middlePairFirst a b) (middlePairSecond a b)
      (middlePair_distinct a b)).symm i).val.val =
      if i.val < a then i.val else i.val + 2 := by
  rw [removeTwoEquivOfDistinct_symm_val,
    removeTwoEquiv_symm_val]
  change ((middlePairFirst a b).succAbove
    ((afterRemovingFirst (middlePairFirst a b)
      (middlePairSecond a b) (middlePair_distinct a b)).succAbove
        i)).val = _
  rw [middlePair_afterRemovingFirst]
  by_cases hi : i.val < a
  · have hlt : Fin.castSucc i <
        (⟨a, by omega⟩ : Fin ((a + b) + 1)) :=
      Fin.lt_def.mpr hi
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hlt' : Fin.castSucc (Fin.castSucc i) <
        middlePairFirst a b := Fin.lt_def.mpr hi
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    simp [hi]
  · have hle : (⟨a, by omega⟩ : Fin ((a + b) + 1)) ≤
        Fin.castSucc i := Fin.le_def.mpr (by
          simp only [Fin.val_castSucc]
          omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hle' : middlePairFirst a b ≤
        Fin.castSucc i.succ := Fin.le_def.mpr (by
          simp only [middlePairFirst, Fin.val_castSucc, Fin.val_succ]
          omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle']
    simp [hi]

/-- Explicit old position of a survivor after deleting a middle pair. -/
def middlePairExpanded (a b : ℕ) (i : Fin (a + b)) :
    Fin ((a + b) + 2) :=
  if h : i.val < a then ⟨i.val, by omega⟩
  else ⟨i.val + 2, by omega⟩

/-- Removing the middle pair sends a survivor index to its expanded middle-pair index. -/
theorem middlePair_survivor_eq_expanded
    (a b : ℕ) (i : Fin (a + b)) :
    ((removeTwoEquivOfDistinct
      (middlePairFirst a b) (middlePairSecond a b)
      (middlePair_distinct a b)).symm i).val =
        middlePairExpanded a b i := by
  apply Fin.ext
  rw [middlePair_survivor_val]
  by_cases hi : i.val < a <;> simp [middlePairExpanded, hi]

/-- The canonical output shore word is the original word with exactly
the selected adjacent pair omitted, preserving numerical order. -/
theorem deleteBoundaryWord_middlePair
    (a b : ℕ) (word : Fin ((a + b) + 2) → Bool)
    (i : Fin (a + b)) :
    PaletteFormalBoundary.deleteBoundaryWord word
      (middlePairFirst a b) (middlePairSecond a b)
      (middlePair_distinct a b) i =
        word (middlePairExpanded a b i) := by
  unfold PaletteFormalBoundary.deleteBoundaryWord
  rw [middlePair_survivor_eq_expanded]

end SymPlGH.Bridge
