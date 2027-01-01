module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoin
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Core.Finite.FiniteCopyFanParallelContraction

/-!
# Exact value of one opposite-shore parallel join

The physical adjacent closure connects the last negative port to the
first positive port. Its surviving boundary keeps the two blocks in
order, so its value is one explicit sum over the joined label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- One opposite parallel join step joins the last left port to the first right port: its value is
    the sum over `x` of the diagram with `x` on both joined ports. -/
theorem oppositeParallelJoinStep_value (a b : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (diagram : PaletteFormalBoundary palette
      (oppositeParallelWord (a+1) (b+1)))
    (left : Fin a → Domain d) (right : Fin b → Domain d) :
    (oppositeParallelJoinStep a b ha palette diagram).sourceValue
      (Fin.append left right) =
      ∑ x : Domain d,
        diagram.sourceValue
          (Fin.append (Fin.snoc left x) (Fin.cons x right)) := by
  unfold oppositeParallelJoinStep
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  change diagram.sourceValue
      ((extendBoundaryAssignment
        (middlePairFirst a b) (middlePairSecond a b)
        ((Fin.append left right) ∘
          Fin.cast (by omega : ((a+b)+2)-2 = a+b) ∘
          removeTwoEquivOfDistinct
            (middlePairFirst a b) (middlePairSecond a b)
            (middlePair_distinct a b)) x) ∘
        Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2)) = _
  rw [lastFirstJoin_extendedAssignment]

end SymPlGH.Bridge
