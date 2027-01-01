module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinValue
public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin

/-!
# Planar extension of an ordered right-shore fan

Connect the last port of a right-shore fan to one side of a left-shore
binary cup, then connect the other side of that cup to the first port
of a right-shore ternary fan. The remaining ports occur in their
original clockwise order. Both joins are adjacent boundary closures.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

theorem rightFanExtend_firstWord (a : ℕ) :
    oppositeParallelWord a 1 =
      Fin.snoc (fun _ : Fin a => false) true := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [oppositeParallelWord]
  | cast j => simp [oppositeParallelWord]

theorem rightFanExtend_secondWord :
    (fun _ : Fin 3 => false) =
      Fin.cons false (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

theorem rightFanExtend_outputWord (a : ℕ) :
    Fin.append (fun _ : Fin a => false)
      (fun _ : Fin 2 => false) =
        (fun _ : Fin (a+2) => false) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp

/-- Two adjacent opposite-shore joins extend the right fan by one
external port while preserving its ordered boundary. -/
def rightFanExtend (a : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (a+1) => false))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (a+2) => false) :=
  let first := oppositeParallelJoinStep a 1 ha palette
    ((fan.juxtapose cup).relabelColour
      (oppositeParallelWord_eq_append (a+1) 2).symm)
  let first := first.relabelColour (rightFanExtend_firstWord a)
  let second := ternary.relabelColour rightFanExtend_secondWord
  (lastFirstPositiveNegativeJoin ha palette
    (fun _ : Fin a => false) (fun _ : Fin 2 => false)
    first second).relabelColour (rightFanExtend_outputWord a)

/-- Exact two-sum value of the physical extension. The two summed
labels are the two ports of the inversion cup. -/
theorem rightFanExtend_value (a : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (a+1) => false))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (left : Fin a → Domain d) (right : Fin 2 → Domain d) :
    (rightFanExtend a ha palette fan cup ternary).sourceValue
        (Fin.append left right) =
      ∑ y : Domain d, (∑ x : Domain d,
          fan.sourceValue (Fin.snoc left x) *
            cup.sourceValue ![x, y]) *
        ternary.sourceValue (Fin.cons y right) := by
  unfold rightFanExtend
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    lastFirstPositiveNegativeJoin_value]
  apply Finset.sum_congr rfl
  intro y _
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]
  have hsnoc : Fin.snoc left y =
      Fin.append left (fun _ : Fin 1 => y) := by
    rw [Fin.snoc_eq_append]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hsnoc, oppositeParallelJoinStep_value]
  apply congrArg₂ (· * ·) ?_ rfl
  apply Finset.sum_congr rfl
  intro x _
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  unfold juxtaposeBoundaryTensor
  have hleft :
      (Fin.append (Fin.snoc left x) (Fin.cons x (fun _ : Fin 1 => y))) ∘
        Fin.castAdd 2 = Fin.snoc left x := by
    funext i
    simp
  have hright :
      (Fin.append (Fin.snoc left x) (Fin.cons x (fun _ : Fin 1 => y))) ∘
        Fin.natAdd (a+1) = ![x,y] := by
    funext i
    fin_cases i <;> simp
  rw [hleft, hright]

end SymPlGH.Bridge
