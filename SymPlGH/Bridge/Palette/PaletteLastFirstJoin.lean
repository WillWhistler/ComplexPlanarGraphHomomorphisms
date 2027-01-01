module

public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteAdjacentMiddleContextConstruction

/-!
# Planar join of the last and first ports of two boundaries

The last port of the first boundary is negative and the first port of
the second is positive. Side-by-side placement makes them adjacent.
Their physical closure leaves the two surviving words concatenated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Boundary word before joining the two adjacent middle ports. -/
def lastFirstWord {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    Fin ((a+b)+2) → Bool :=
  fun i => Fin.append (Fin.snoc headWord false)
    (Fin.cons true suffix)
      (Fin.cast (by omega : (a+b)+2 = (a+1)+(b+1)) i)

theorem lastFirstWord_middle_first {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    lastFirstWord headWord suffix (middlePairFirst a b) = false := by
  change Fin.append (Fin.snoc headWord false) (Fin.cons true suffix)
    (⟨a, by omega⟩ : Fin ((a+1)+(b+1))) = false
  have hindex : (⟨a, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.castAdd (b+1) (Fin.last a) := Fin.ext rfl
  rw [hindex, Fin.append_left]
  simp

theorem lastFirstWord_middle_second {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    lastFirstWord headWord suffix (middlePairSecond a b) = true := by
  change Fin.append (Fin.snoc headWord false) (Fin.cons true suffix)
    (⟨a+1, by omega⟩ : Fin ((a+1)+(b+1))) = true
  have hindex : (⟨a+1, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) (0 : Fin (b+1)) := Fin.ext rfl
  rw [hindex, Fin.append_right]
  simp

private theorem lastFirstWord_prefix {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    middlePrefix a b (lastFirstWord headWord suffix) = headWord := by
  funext i
  change Fin.append (Fin.snoc headWord false) (Fin.cons true suffix)
    (⟨i.val, by omega⟩ : Fin ((a+1)+(b+1))) = headWord i
  have hindex : (⟨i.val, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.castAdd (b+1) i.castSucc := Fin.ext rfl
  rw [hindex, Fin.append_left, Fin.snoc_castSucc]

private theorem lastFirstWord_suffix {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    middleSuffix a b (lastFirstWord headWord suffix) = suffix := by
  funext i
  change Fin.append (Fin.snoc headWord false) (Fin.cons true suffix)
    (⟨a+2+i.val, by omega⟩ : Fin ((a+1)+(b+1))) = suffix i
  have hindex : (⟨a+2+i.val, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) i.succ := Fin.ext (by simp; omega)
  rw [hindex, Fin.append_right]
  simp

theorem lastFirstWord_deleted {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    PaletteFormalBoundary.deleteBoundaryWord
        (lastFirstWord headWord suffix)
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b) =
      Fin.append headWord suffix := by
  rw [middlePair_deleted_word,
    lastFirstWord_prefix, lastFirstWord_suffix]

/-- Join two actual planar boundaries at their adjacent opposite-shore
middle ports. At least one first-boundary port survives, providing the
planarity predecessor witness. -/
def lastFirstJoin {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord false))
    (second : PaletteFormalBoundary palette (Fin.cons true suffix)) :
    PaletteFormalBoundary palette (Fin.append headWord suffix) :=
  let normalized := (first.juxtapose second).castPortCount
    (by omega : (a+1)+(b+1) = (a+b)+2)
  let normalized := normalized.relabelColour
    (show (Fin.append (Fin.snoc headWord false)
      (Fin.cons true suffix)) ∘
        Fin.cast (by omega : (a+b)+2 = (a+1)+(b+1)) =
      lastFirstWord headWord suffix from rfl)
  (normalized.closeMiddleCanonical ha
    (by rw [lastFirstWord_middle_first,
      lastFirstWord_middle_second]; decide)).relabelColour
        (lastFirstWord_deleted headWord suffix)

end SymPlGH.Bridge
