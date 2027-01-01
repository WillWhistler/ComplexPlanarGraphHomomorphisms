module

public import SymPlGH.Bridge.Palette.PaletteLastCableCoordinateBend
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
/-!
# Bend the final negative cable of a mixed boundary

The existing positive suffix is moved across the boundary cut, a
positive coordinate cup is placed at the negative/positive seam, and
the suffix is returned after the cup. The adjacent bundle closure
turns the final negative cable into the first positive cable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

theorem mixed_cup_assoc_word (a b N : ℕ) :
    Fin.append
        (Fin.append (fun _ : Fin b => true)
          (fun _ : Fin (a+N) => false))
        (fun _ : Fin (N+N) => true) ∘
          Fin.cast (Nat.add_assoc b (a+N) (N+N)).symm =
      Fin.append (fun _ : Fin b => true)
        (Fin.append (fun _ : Fin (a+N) => false)
          (fun _ : Fin (N+N) => true)) := by
  funext i
  have h := congrFun
    (Fin.append_assoc (fun _ : Fin b => true)
      (fun _ : Fin (a+N) => false)
      (fun _ : Fin (N+N) => true))
    (Fin.cast (Nat.add_assoc b (a+N) (N+N)).symm i)
  simpa using h

theorem mixed_cup_normalize_word (a b N : ℕ) :
    Fin.append
        (Fin.append (fun _ : Fin (a+N) => false)
          (fun _ : Fin (N+N) => true))
        (fun _ : Fin b => true) ∘
          Fin.cast (show
            (a+N+(N+N))+b = (a+N)+((N+b)+N) by omega).symm =
      oppositeParallelWord (a+N) ((N+b)+N) := by
  let neg := fun _ : Fin (a+N) => false
  let cup := fun _ : Fin (N+N) => true
  let old := fun _ : Fin b => true
  have hpositive : Fin.append cup old =
      (fun _ : Fin ((N+N)+b) => true) := by
    funext j
    cases j using Fin.addCases <;> simp [cup, old]
  funext i
  have hassoc := congrFun (Fin.append_assoc neg cup old)
    (Fin.cast (show
      (a+N+(N+N))+b = (a+N)+((N+b)+N) by omega).symm i)
  simp only [Function.comp_apply]
  rw [hassoc, hpositive]
  have hword : Fin.append neg
      (fun _ : Fin ((N+N)+b) => true) =
      oppositeParallelWord (a+N) ((N+N)+b) :=
    (oppositeParallelWord_eq_append (a+N) ((N+N)+b)).symm
  rw [hword]
  simp [oppositeParallelWord]

/-- Attach one coordinate cup at the negative/positive seam of an
already mixed boundary, preserving the planar gadget certificate. -/
def bendLastNegativeCableOfMixed
    (palette : Palette F d) (a b N : ℕ) (ha : 0 < a)
    (host : PaletteFormalBoundary palette
      (oppositeParallelWord (a+N) b))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin (N+N) => true)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord a (N+b)) :=
  let neg := fun _ : Fin (a+N) => false
  let pos := fun _ : Fin b => true
  let cupWord := fun _ : Fin (N+N) => true
  let split := host.relabelColour
    (oppositeParallelWord_eq_append (a+N) b)
  let rotated := split.rotateBlockSwap neg pos
  let placed := (rotated.juxtapose cup).castPortCount
    (Nat.add_assoc b (a+N) (N+N))
  let placed := placed.relabelColour
    (mixed_cup_assoc_word a b N)
  let shifted := placed.rotateBlockSwap pos
    (Fin.append neg cupWord)
  let normalized := (shifted.castPortCount
    (show (a+N+(N+N))+b = (a+N)+((N+b)+N)
      by omega)).relabelColour
        (mixed_cup_normalize_word a b N)
  closeOppositeParallelBundle palette a (N+b) ha N normalized

end SymPlGH.Bridge
