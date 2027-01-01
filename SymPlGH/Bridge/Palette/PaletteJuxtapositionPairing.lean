module

public import SymPlGH.Bridge.Palette.PalettePartialContextValue
public import SymPlGH.Bridge.Palette.PaletteRectangularPairing

/-!
# Pairing a juxtaposition with a partial context

Reversed closure of two side-by-side tensors can be evaluated by
first contracting the right tensor against the initial context block.
The lemma includes zero-width boundaries and empty domains.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

open SymPlGH.Diagram.OrderedGadget

variable {K L : Type} [Field K] [Field L] {d m n : ℕ}
variable {palette : Palette K d} {word : Fin m → Bool}

/-- Transport a formal boundary along equality of its colour word. -/
def relabelColour {newWord : Fin m → Bool}
    (h : word = newWord)
    (diagram : PaletteFormalBoundary palette word) :
    PaletteFormalBoundary palette newWord := by
  cases h
  exact diagram

/-- Relabelling the colour word does not change the value. -/
@[simp] theorem sourceValue_relabelColour {newWord : Fin m → Bool}
    (h : word = newWord)
    (diagram : PaletteFormalBoundary palette word) :
    (diagram.relabelColour h).sourceValue = diagram.sourceValue := by
  cases h
  rfl

/-- Relabelling colours keeps the target value. -/
@[simp] theorem targetValue_relabelColour {newWord : Fin m → Bool}
    (h : word = newWord)
    (diagram : PaletteFormalBoundary palette word)
    (target : Palette L d) :
    (diagram.relabelColour h).targetValue target =
      diagram.targetValue target := by
  cases h
  rfl

/-- Reindex only a formal diagram's type-level port count. -/
def castPortCount (h : m = n)
    (diagram : PaletteFormalBoundary palette word) :
    PaletteFormalBoundary palette (word ∘ Fin.cast h.symm) where
  gadget := diagram.gadget.castPortCount h
  planar := castPortCount_isComponentwiseOuterPlane h
    diagram.gadget diagram.planar
  cert := diagram.cert.castPortCount h
  word := by
    rw [PaletteFlagGadget.typedColour_castPortCount_general,
      diagram.word]

/-- Casting the port count reindexes the value along the cast. -/
@[simp] theorem sourceValue_castPortCount (h : m = n)
    (diagram : PaletteFormalBoundary palette word) :
    (diagram.castPortCount h).sourceValue =
      fun assignment => diagram.sourceValue (assignment ∘ Fin.cast h) := by
  funext assignment
  exact evaluate_castPortCount h diagram.gadget assignment

/-- Casting the port count reindexes the target value along the cast. -/
@[simp] theorem targetValue_castPortCount (h : m = n)
    (diagram : PaletteFormalBoundary palette word)
    (target : Palette L d) :
    (diagram.castPortCount h).targetValue target =
      fun assignment => diagram.targetValue target
        (assignment ∘ Fin.cast h) := by
  funext assignment
  rw [targetValue, castPortCount,
    PaletteFlagGadget.reinterpretedGadget_castPortCount,
    evaluate_castPortCount]
  rfl

end PaletteFormalBoundary

/-- Opposite reversal swaps the two colour blocks, with an explicit
port-count cast. -/
theorem oppositeReversedWord_append_cast {m n : ℕ}
    (first : Fin m → Bool) (second : Fin n → Bool) :
    oppositeReversedWord (Fin.append first second) ∘
        Fin.cast (Nat.add_comm n m) =
      Fin.append (oppositeReversedWord second)
        (oppositeReversedWord first) := by
  funext index
  have h := Fin.append_rev first second
    (Fin.cast (Nat.add_comm n m) index)
  change (!(Fin.append first second
    (Fin.rev (Fin.cast (Nat.add_comm n m) index)))) =
      Fin.append (oppositeReversedWord second)
        (oppositeReversedWord first) index
  rw [h]
  refine Fin.addCases (fun left => ?_) (fun right => ?_) index
  · simp [oppositeReversedWord]
  · simp [oppositeReversedWord]

namespace PaletteFormalBoundary

variable {K : Type} [Field K] {d m n : ℕ}
variable {palette : Palette K d}

/-- View an opposite context for a concatenated word as two opposite
blocks in the order needed for partial gluing. -/
def splitOppositeContext
    (first : Fin m → Bool) (second : Fin n → Bool)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord (Fin.append first second))) :
    PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord second)
        (oppositeReversedWord first)) := by
  have hword :
      oppositeReversedWord (Fin.append first second) ∘
          Fin.cast (Nat.add_comm m n).symm =
        Fin.append (oppositeReversedWord second)
          (oppositeReversedWord first) := by
    exact oppositeReversedWord_append_cast first second
  exact (context.castPortCount (Nat.add_comm m n)).relabelColour hword

/-- Splitting a context for a juxtaposition at the block boundary does not change its value, up to
    reindexing the ports along the cast `m + n = n + m`. -/
@[simp] theorem sourceValue_splitOppositeContext
    (first : Fin m → Bool) (second : Fin n → Bool)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord (Fin.append first second))) :
    (context.splitOppositeContext first second).sourceValue =
      fun assignment => context.sourceValue
        (assignment ∘ Fin.cast (Nat.add_comm m n)) := by
  simp only [splitOppositeContext, sourceValue_relabelColour,
    sourceValue_castPortCount]

/-- The target value of a split opposite context is the context's target value reindexed along the
    cast `m + n = n + m`. -/
@[simp] theorem targetValue_splitOppositeContext
    {L : Type} [Field L]
    (first : Fin m → Bool) (second : Fin n → Bool)
    (context : PaletteFormalBoundary palette
      (oppositeReversedWord (Fin.append first second)))
    (target : Palette L d) :
    (context.splitOppositeContext first second).targetValue target =
      fun assignment => context.targetValue target
        (assignment ∘ Fin.cast (Nat.add_comm m n)) := by
  simp only [splitOppositeContext, targetValue_relabelColour,
    targetValue_castPortCount]

end PaletteFormalBoundary

end SymPlGH.Bridge
