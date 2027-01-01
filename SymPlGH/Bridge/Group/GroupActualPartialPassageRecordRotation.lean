module

public import SymPlGH.Bridge.Group.GroupActualCyclicPassageCodeState

/-!
# Place a new actual record cable beside existing record ports

The charged passage series has cyclic order: physical suffix, readout
tail, old records, new cable. A physical rotation of the outer cut
puts old records and the new cable first, followed by the physical
word. The rotation preserves the actual palette certificate and item
count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

theorem GroupActualPartialPassageRecordRotation.allPositiveAppend (x y : ℕ) :
    (fun _ : Fin (x+y) => true) =
      Fin.append (fun _ : Fin x => true)
        (fun _ : Fin y => true) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp
open GroupActualPartialPassageRecordRotation

/-- An actual cyclic exchange of two all-positive boundary blocks. -/
def rotateAllPositiveBlocks (p q : ℕ)
    (palette : Palette F d)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (p+q) => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (q+p) => true) :=
  let split := source.relabelColour (allPositiveAppend p q)
  let rotated := split.rotateBlockSwap
    (fun _ : Fin p => true) (fun _ : Fin q => true)
  rotated.relabelColour (allPositiveAppend q p).symm

/-- A cyclic exchange reads the same scalar in exchanged block order. -/
theorem rotateAllPositiveBlocks_value (p q : ℕ)
    (palette : Palette F d)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (p+q) => true))
    (left : Fin p → Domain d) (right : Fin q → Domain d) :
    (rotateAllPositiveBlocks p q palette source).sourceValue
      (Fin.append right left) =
        source.sourceValue (Fin.append left right) := by
  unfold rotateAllPositiveBlocks
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateBlockSwap,
    PaletteFormalBoundary.sourceValue_relabelColour]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases i using Fin.addCases with
  | left j =>
      rw [finAddFlip_apply_castAdd, Fin.append_right,
        Fin.append_left]
  | right j =>
      rw [finAddFlip_apply_natAdd, Fin.append_left,
        Fin.append_right]

end SymPlGH.Bridge
