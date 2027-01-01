module

public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue

/-!
# Planar positive-to-negative last-to-first join

The final positive port of the first boundary and initial negative
port of the second are adjacent after juxtaposition. Their closure
preserves the two surviving boundary blocks in order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

def positiveNegativeLastFirstWord {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    Fin ((a+b)+2) → Bool :=
  fun i => Fin.append (Fin.snoc headWord true)
    (Fin.cons false suffix)
      (Fin.cast (by omega : (a+b)+2 = (a+1)+(b+1)) i)

theorem positiveNegativeLastFirstWord_middle_first {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    positiveNegativeLastFirstWord headWord suffix
      (middlePairFirst a b) = true := by
  change Fin.append (Fin.snoc headWord true) (Fin.cons false suffix)
    (⟨a, by omega⟩ : Fin ((a+1)+(b+1))) = true
  have hindex : (⟨a, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.castAdd (b+1) (Fin.last a) := Fin.ext rfl
  rw [hindex, Fin.append_left, Fin.snoc_last]

theorem positiveNegativeLastFirstWord_middle_second {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    positiveNegativeLastFirstWord headWord suffix
      (middlePairSecond a b) = false := by
  change Fin.append (Fin.snoc headWord true) (Fin.cons false suffix)
    (⟨a+1, by omega⟩ : Fin ((a+1)+(b+1))) = false
  have hindex : (⟨a+1, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) (0 : Fin (b+1)) := Fin.ext rfl
  rw [hindex, Fin.append_right]
  simp

private theorem positiveNegativeLastFirstWord_prefix {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    middlePrefix a b
      (positiveNegativeLastFirstWord headWord suffix) = headWord := by
  funext i
  change Fin.append (Fin.snoc headWord true) (Fin.cons false suffix)
    (⟨i.val, by omega⟩ : Fin ((a+1)+(b+1))) = headWord i
  have hindex : (⟨i.val, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.castAdd (b+1) i.castSucc := Fin.ext rfl
  rw [hindex, Fin.append_left, Fin.snoc_castSucc]

private theorem positiveNegativeLastFirstWord_suffix {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    middleSuffix a b
      (positiveNegativeLastFirstWord headWord suffix) = suffix := by
  funext i
  change Fin.append (Fin.snoc headWord true) (Fin.cons false suffix)
    (⟨a+2+i.val, by omega⟩ : Fin ((a+1)+(b+1))) = suffix i
  have hindex : (⟨a+2+i.val, by omega⟩ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) i.succ := Fin.ext (by simp; omega)
  rw [hindex, Fin.append_right]
  simp

theorem positiveNegativeLastFirstWord_deleted {a b : ℕ}
    (headWord : Fin a → Bool) (suffix : Fin b → Bool) :
    PaletteFormalBoundary.deleteBoundaryWord
        (positiveNegativeLastFirstWord headWord suffix)
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b) =
      Fin.append headWord suffix := by
  rw [middlePair_deleted_word,
    positiveNegativeLastFirstWord_prefix,
    positiveNegativeLastFirstWord_suffix]

/-- Join an actual positive final port to an actual negative initial
port, preserving every other exposed port in its cyclic order. -/
def lastFirstPositiveNegativeJoin {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix)) :
    PaletteFormalBoundary palette (Fin.append headWord suffix) :=
  let normalized := (first.juxtapose second).castPortCount
    (by omega : (a+1)+(b+1) = (a+b)+2)
  let normalized := normalized.relabelColour
    (show (Fin.append (Fin.snoc headWord true)
      (Fin.cons false suffix)) ∘
        Fin.cast (by omega : (a+b)+2 = (a+1)+(b+1)) =
      positiveNegativeLastFirstWord headWord suffix from rfl)
  (normalized.closeMiddleCanonical ha
    (by rw [positiveNegativeLastFirstWord_middle_first,
      positiveNegativeLastFirstWord_middle_second]; decide)).relabelColour
        (positiveNegativeLastFirstWord_deleted headWord suffix)

/-- The physical join is the one-label contraction of the two
source boundary tables. -/
theorem lastFirstPositiveNegativeJoin_value {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (left : Fin a → Domain d) (right : Fin b → Domain d) :
    (lastFirstPositiveNegativeJoin ha palette headWord suffix first second).sourceValue
      (Fin.append left right) =
      ∑ x : Domain d,
        first.sourceValue (Fin.snoc left x) *
          second.sourceValue (Fin.cons x right) := by
  unfold lastFirstPositiveNegativeJoin
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount,
    PaletteFormalBoundary.sourceValue_juxtapose]
  change juxtaposeBoundaryTensor (a+1) (b+1)
    first.sourceValue second.sourceValue
      ((extendBoundaryAssignment
        (middlePairFirst a b) (middlePairSecond a b)
        ((Fin.append left right) ∘
          Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘
          removeTwoEquivOfDistinct
            (middlePairFirst a b) (middlePairSecond a b)
            (middlePair_distinct a b)) x) ∘
        Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2)) = _
  rw [lastFirstJoin_extendedAssignment]
  unfold juxtaposeBoundaryTensor
  have hleft :
      (Fin.append (Fin.snoc left x) (Fin.cons x right)) ∘
        Fin.castAdd (b+1) = Fin.snoc left x := by
    funext i
    simp
  have hright :
      (Fin.append (Fin.snoc left x) (Fin.cons x right)) ∘
        Fin.natAdd (a+1) = Fin.cons x right := by
    funext i
    simp
  rw [hleft, hright]

end SymPlGH.Bridge
