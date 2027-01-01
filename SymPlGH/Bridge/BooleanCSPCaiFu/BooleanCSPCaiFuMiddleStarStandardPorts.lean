module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarPlanarGeometry
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryStarOpenWitness
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary

/-!
# Standard physical port order for the middle-survivor star

The first port is distinguished. The remaining ports have their
physical order, with a selected survivor between the before and
after blocks. These maps connect the actual collar schedule to the
original signature's ordered table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Tail-port count for a middle-survivor physical boundary. -/
def middleStarTailCount (before after : ℕ) : ℕ :=
  (before + 1) + after

/-- The retained tail port in the standard tail index type. -/
def middleStarTailSurvivor (before after : ℕ) :
    Fin (middleStarTailCount before after) :=
  ⟨before, by simp [middleStarTailCount]; omega⟩

/-- One tail port before the survivor. -/
def middleStarTailBefore (before after : ℕ)
    (j : Fin before) : Fin (middleStarTailCount before after) :=
  ⟨j.val, by simp [middleStarTailCount]; omega⟩

/-- One tail port after the survivor. -/
def middleStarTailAfter (before after : ℕ)
    (j : Fin after) : Fin (middleStarTailCount before after) :=
  ⟨before + 1 + j.val, by simp [middleStarTailCount]⟩

/-- The source signature's full physical slot for a tail port. -/
def middleStarTailSlot (before after : ℕ)
    (tail : Fin (middleStarTailCount before after)) :
    Fin ((before + 2) + after) :=
  ⟨tail.val + 1, by
    have h := tail.isLt
    simp only [middleStarTailCount] at h
    omega⟩

/-- The canonical full-order equivalence sends physical port zero to
the distinguished `none` slot and every later port to its tail slot. -/
def middleStarFullOrder (before after : ℕ) :
    Fin ((before + 2) + after) ≃
      Option (Fin (middleStarTailCount before after)) :=
  (finCongr (by simp [middleStarTailCount]; omega)).trans
    (finSuccEquiv (middleStarTailCount before after))

/-- The full order of the middle star sends the first slot to `none`. -/
@[simp] theorem middleStarFullOrder_first
    (before after : ℕ) :
    middleStarFullOrder before after
        (middleStarFirst before after) = none := by
  simp [middleStarFullOrder, middleStarFirst]

/-- The full order of the middle star sends a tail slot to its tail position. -/
@[simp] theorem middleStarFullOrder_tail
    (before after : ℕ)
    (tail : Fin (middleStarTailCount before after)) :
    middleStarFullOrder before after
        (middleStarTailSlot before after tail) =
      some tail := by
  have hslot :
      (finCongr (by simp [middleStarTailCount]; omega :
          (before + 2) + after =
            middleStarTailCount before after + 1))
          (middleStarTailSlot before after tail) =
        tail.succ := Fin.ext rfl
  simp [middleStarFullOrder, hslot]

/-- The tail slot of the surviving port is the middle-star survivor. -/
@[simp] theorem middleStarTailSlot_survivor
    (before after : ℕ) :
    middleStarTailSlot before after
        (middleStarTailSurvivor before after) =
      middleStarSurvivor before after := Fin.ext rfl

/-- The tail slot of the `j`-th port before the removed pair is the `j`-th middle-star port before
    it. -/
@[simp] theorem middleStarTailSlot_before
    (before after : ℕ) (j : Fin before) :
    middleStarTailSlot before after
        (middleStarTailBefore before after j) =
      middleStarBefore before after j := Fin.ext rfl

/-- The tail slot of the `j`-th port after the removed pair is the `j`-th retained suffix port past
    the first `before + 2` ports. -/
@[simp] theorem middleStarTailSlot_after
    (before after : ℕ) (j : Fin after) :
    middleStarTailSlot before after
        (middleStarTailAfter before after j) =
      retainedSuffixPort (before + 2) after j := by
  apply Fin.ext
  dsimp [middleStarTailSlot, middleStarTailAfter,
    retainedSuffixPort]
  omega

/-- The original ordered signature, with the distinguished first
slot and its physical tail slots left in place. -/
def middleStarStandardSource
    {K : Type} [Field K]
    (before after : ℕ)
    (original : Fin 2 →
      (Fin (middleStarTailCount before after) → Fin 2) → K) :
    (Fin ((before + 2) + after) → Fin 2) → K :=
  fun bits => original (bits (middleStarFirst before after))
    (fun tail => bits (middleStarTailSlot before after tail))

/-- Normalized unary weight at a closed port before the survivor. -/
def middleStarBeforeProbe
    {K : Type} [Field K]
    (before after : ℕ)
    (weight : Fin (middleStarTailCount before after) → K) :
    Fin before → Fin 2 → K :=
  fun j state => if state = 0 then 1 else
    weight (middleStarTailBefore before after j)

/-- Normalized unary weight at a closed port after the survivor. -/
def middleStarAfterProbe
    {K : Type} [Field K]
    (before after : ℕ)
    (weight : Fin (middleStarTailCount before after) → K) :
    Fin after → Fin 2 → K :=
  fun j state => if state = 0 then 1 else
    weight (middleStarTailAfter before after j)

end SymPlGH.Bridge
