module

public import SymPlGH.Bridge.Palette.PaletteAdjacentMiddlePairIndex
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation

/-!
# Physical equality-strand opener at a middle adjacent pair

The output context is cyclically split into the surviving suffix and
prefix. Rotate it to bring those blocks into the order prefix, suffix;
juxtapose one actual free strand; rotate the suffix block back to the
front. The intervening casts only reassociate finite port counts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

/-- The colours before the middle pair. -/
def middlePrefix (a b : ℕ)
    (word : Fin ((a + b) + 2) → Bool) : Fin a → Bool :=
  fun i => word ⟨i.val, by omega⟩

/-- The colours after the middle pair. -/
def middleSuffix (a b : ℕ)
    (word : Fin ((a + b) + 2) → Bool) : Fin b → Bool :=
  fun i => word ⟨a + 2 + i.val, by omega⟩

/-- The output word is the old prefix followed by the old suffix. -/
theorem middlePair_deleted_word
    (a b : ℕ) (word : Fin ((a + b) + 2) → Bool) :
    PaletteFormalBoundary.deleteBoundaryWord word
      (middlePairFirst a b) (middlePairSecond a b)
      (middlePair_distinct a b) =
        Fin.append (middlePrefix a b word)
          (middleSuffix a b word) := by
  funext i
  rw [deleteBoundaryWord_middlePair]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    change word (middlePairExpanded a b (Fin.castAdd b j)) =
      word ⟨j.val, by omega⟩
    congr 1
    apply Fin.ext
    simp [middlePairExpanded, Fin.val_castAdd]
  · rw [Fin.append_right]
    change word (middlePairExpanded a b (Fin.natAdd a j)) =
      word ⟨a + 2 + j.val, by omega⟩
    congr 1
    apply Fin.ext
    have hge : ¬(Fin.natAdd a j).val < a := by
      simp
    simp [middlePairExpanded, hge]
    omega

end SymPlGH.Bridge
