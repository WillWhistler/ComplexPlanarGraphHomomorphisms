module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTwoCopyGram
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteVisibleRotation

/-!
# Physical planar two-copy ternary Gram gadget

Two right-ternary boundaries and two left binary-equality
boundaries are placed cyclically and joined by four adjacent
opposite-shore pair closures. The two exposed right ports are the
original first ports of the ternary sources. The intermediate cyclic
rotations preserve each source's port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

def crossedWord10 : Fin 10 → Bool :=
  ![false, false, false, true, true,
    false, false, false, true, true]

def crossedWord8 : Fin 8 → Bool :=
  ![false, false, true, false, false, false, true, true]

def crossedWord6 : Fin 6 → Bool :=
  ![false, false, false, false, true, true]

def crossedWord4 : Fin 4 → Bool :=
  ![false, false, false, true]

theorem crossed_initialWord :
    Fin.append
      (Fin.append
        (Fin.append (fun _ : Fin 3 => false)
          (fun _ : Fin 2 => true))
        (fun _ : Fin 3 => false))
      (fun _ : Fin 2 => true) = crossedWord10 := by
  funext port
  fin_cases port <;> decide

theorem crossed_word8 :
    PaletteFormalBoundary.deleteBoundaryWord crossedWord10
      (2 : Fin 10) 3 (by decide) = crossedWord8 := by
  funext port
  fin_cases port <;> decide

theorem crossed_word6 :
    PaletteFormalBoundary.deleteBoundaryWord crossedWord8
      (2 : Fin 8) 3 (by decide) = crossedWord6 := by
  funext port
  fin_cases port <;> decide

theorem crossed_word4 :
    PaletteFormalBoundary.deleteBoundaryWord crossedWord6
      (3 : Fin 6) 4 (by decide) = crossedWord4 := by
  funext port
  fin_cases port <;> decide

theorem crossed_word2 :
    PaletteFormalBoundary.deleteBoundaryWord crossedWord4
      (3 : Fin 4) 0 (by decide) =
        (fun _ : Fin 2 => false) := by
  funext port
  fin_cases port <;> decide

/-- One physical cyclic turn makes the original first source port
the middle port, leaving both internal ports adjacent to bridges. -/
def crossedRotatedSource
    (palette : Palette F d)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  source.rotate.relabelColour (by
    funext port
    rfl)

private theorem crossedRotatedSource_value
    (palette : Palette F d)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (a b c : Domain d) :
    (crossedRotatedSource palette source).sourceValue ![a, b, c] =
      source.sourceValue ![b, c, a] := by
  simp only [crossedRotatedSource,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  change source.sourceValue
    (![a, b, c] ∘ finRotate 3) = _
  congr 1
  funext port
  fin_cases port <;> simp [finRotate_apply]

def crossedJoined
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette crossedWord10 :=
  ((((crossedRotatedSource palette sourceA).juxtapose wireA).juxtapose
      (crossedRotatedSource palette sourceB)).juxtapose wireB).relabelColour
    crossed_initialWord

def crossedFirst
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette crossedWord8 :=
  ((crossedJoined palette sourceA sourceB wireA wireB).closeAdjacentCanonical
    (2 : Fin 10) 3 1
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour crossed_word8

private theorem crossedFirst_extended
    (hdistinct : (2 : Fin 10) ≠ 3)
    (outer : Fin 8 → Domain d) (x : Domain d) :
    extendBoundaryAssignment (2 : Fin 10) 3
      (outer ∘ removeTwoEquivOfDistinct
        (2 : Fin 10) 3 hdistinct) x =
      ![outer 0, outer 1, x, x, outer 2,
        outer 3, outer 4, outer 5, outer 6, outer 7] := by
  funext port
  fin_cases port <;>
    simp [extendBoundaryAssignment,
      removeTwoEquivOfDistinct] <;> congr 1

private theorem crossedJoined_value
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 8 → Domain d) (x : Domain d) :
    (crossedJoined palette sourceA sourceB wireA wireB).sourceValue
        ![outer 0, outer 1, x, x, outer 2,
          outer 3, outer 4, outer 5, outer 6, outer 7] =
      ((sourceA.sourceValue ![outer 1, x, outer 0] *
          wireA.sourceValue ![x, outer 2]) *
        sourceB.sourceValue ![outer 4, outer 5, outer 3]) *
        wireB.sourceValue ![outer 6, outer 7] := by
  let tuple : Fin 10 → Domain d :=
    ![outer 0, outer 1, x, x, outer 2,
      outer 3, outer 4, outer 5, outer 6, outer 7]
  have hA : ((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 3) ∘
      Fin.castAdd 2 = ![outer 0, outer 1, x] := by
    funext i
    fin_cases i <;> rfl
  have hB : ((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 3) ∘
      Fin.natAdd 3 = ![x, outer 2] := by
    funext i
    fin_cases i <;> rfl
  have hC : (tuple ∘ Fin.castAdd 2) ∘ Fin.natAdd 5 =
      ![outer 3, outer 4, outer 5] := by
    funext i
    fin_cases i <;> rfl
  have hD : tuple ∘ Fin.natAdd 8 =
      ![outer 6, outer 7] := by
    funext i
    fin_cases i <;> rfl
  simp only [crossedJoined,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  change (crossedRotatedSource palette sourceA).sourceValue
      (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 3) ∘ Fin.castAdd 2) *
    wireA.sourceValue
      (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 3) ∘ Fin.natAdd 3) *
    (crossedRotatedSource palette sourceB).sourceValue
      ((tuple ∘ Fin.castAdd 2) ∘ Fin.natAdd 5) *
    wireB.sourceValue (tuple ∘ Fin.natAdd 8) = _
  rw [hA, hB, hC, hD,
    crossedRotatedSource_value,
    crossedRotatedSource_value]

private theorem crossedFirst_value
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 8 → Domain d) :
    (crossedFirst palette sourceA sourceB wireA wireB).sourceValue outer =
      ∑ x : Domain d,
        ((sourceA.sourceValue ![outer 1, x, outer 0] *
            wireA.sourceValue ![x, outer 2]) *
          sourceB.sourceValue ![outer 4, outer 5, outer 3]) *
          wireB.sourceValue ![outer 6, outer 7] := by
  unfold crossedFirst
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  rw [crossedFirst_extended]
  exact crossedJoined_value palette sourceA sourceB wireA wireB outer x

def crossedSecond
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette crossedWord6 :=
  ((crossedFirst palette sourceA sourceB wireA wireB).closeAdjacentCanonical
    (2 : Fin 8) 3 1
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour crossed_word6

private theorem crossedSecond_extended
    (hdistinct : (2 : Fin 8) ≠ 3)
    (outer : Fin 6 → Domain d) (y : Domain d) :
    extendBoundaryAssignment (2 : Fin 8) 3
      (outer ∘ removeTwoEquivOfDistinct
        (2 : Fin 8) 3 hdistinct) y =
      ![outer 0, outer 1, y, y,
        outer 2, outer 3, outer 4, outer 5] := by
  funext port
  fin_cases port <;>
    simp [extendBoundaryAssignment,
      removeTwoEquivOfDistinct] <;> congr 1

private theorem crossedSecond_value
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 6 → Domain d) :
    (crossedSecond palette sourceA sourceB wireA wireB).sourceValue outer =
      ∑ y : Domain d, ∑ x : Domain d,
        ((sourceA.sourceValue ![outer 1, x, outer 0] *
            wireA.sourceValue ![x, y]) *
          sourceB.sourceValue ![outer 2, outer 3, y]) *
          wireB.sourceValue ![outer 4, outer 5] := by
  unfold crossedSecond
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro y _
  rw [crossedSecond_extended, crossedFirst_value]
  rfl

def crossedThird
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette crossedWord4 :=
  ((crossedSecond palette sourceA sourceB wireA wireB).closeAdjacentCanonical
    (3 : Fin 6) 4 2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour crossed_word4

private theorem crossedThird_extended
    (hdistinct : (3 : Fin 6) ≠ 4)
    (outer : Fin 4 → Domain d) (z : Domain d) :
    extendBoundaryAssignment (3 : Fin 6) 4
      (outer ∘ removeTwoEquivOfDistinct
        (3 : Fin 6) 4 hdistinct) z =
      ![outer 0, outer 1, outer 2,
        z, z, outer 3] := by
  funext port
  fin_cases port <;>
    simp [extendBoundaryAssignment,
      removeTwoEquivOfDistinct] <;> congr 1

private theorem crossedThird_value
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 4 → Domain d) :
    (crossedThird palette sourceA sourceB wireA wireB).sourceValue outer =
      ∑ z : Domain d, ∑ y : Domain d, ∑ x : Domain d,
        ((sourceA.sourceValue ![outer 1, x, outer 0] *
            wireA.sourceValue ![x, y]) *
          sourceB.sourceValue ![outer 2, z, y]) *
          wireB.sourceValue ![z, outer 3] := by
  unfold crossedThird
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro z _
  rw [crossedThird_extended, crossedSecond_value]
  rfl

/-- The two source first ports survive the last cyclic seam
closure as an actual negative two-port planar boundary. -/
def caiFuTwoCopyPhysical
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  ((crossedThird palette sourceA sourceB wireA wireB).closeAdjacentCanonical
    (3 : Fin 4) 0 2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour crossed_word2

private theorem crossedFinal_extended
    (hdistinct : (3 : Fin 4) ≠ 0)
    (outer : Fin 2 → Domain d) (w : Domain d) :
    extendBoundaryAssignment (3 : Fin 4) 0
      (outer ∘ removeTwoEquivOfDistinct
        (3 : Fin 4) 0 hdistinct) w =
      ![w, outer 0, outer 1, w] := by
  funext port
  fin_cases port <;>
    simp [extendBoundaryAssignment,
      removeTwoEquivOfDistinct] <;> congr 1

/-- The four ordered physical closures give precisely the crossed
two-copy tensor with two intervening wire signatures. -/
theorem caiFuTwoCopyPhysical_value
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 2 → Domain d) :
    (caiFuTwoCopyPhysical palette sourceA sourceB wireA wireB).sourceValue
        outer =
      ∑ w : Domain d, ∑ z : Domain d,
        ∑ y : Domain d, ∑ x : Domain d,
          ((sourceA.sourceValue ![outer 0, x, w] *
              wireA.sourceValue ![x, y]) *
            sourceB.sourceValue ![outer 1, z, y]) *
            wireB.sourceValue ![z, w] := by
  unfold caiFuTwoCopyPhysical
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro w _
  rw [crossedFinal_extended, crossedThird_value]
  rfl

/-- Two literal equality wires collapse the four closure sums to
the crossed Gram contraction of the two right-ternary sources. -/
theorem caiFuTwoCopyPhysical_copyValue
    (palette : Palette F d)
    (sourceA sourceB : PaletteFormalBoundary palette
      (fun _ : Fin 3 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hwireA : ∀ a b : Domain d,
      wireA.sourceValue ![a, b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Domain d,
      wireB.sourceValue ![a, b] = if a = b then 1 else 0)
    (outer : Fin 2 → Domain d) :
    (caiFuTwoCopyPhysical palette sourceA sourceB wireA wireB).sourceValue
        outer =
      ∑ w : Domain d, ∑ x : Domain d,
        sourceA.sourceValue ![outer 0, x, w] *
          sourceB.sourceValue ![outer 1, w, x] := by
  rw [caiFuTwoCopyPhysical_value]
  simp_rw [hwireA, hwireB]
  simp

end SymPlGH.Bridge
