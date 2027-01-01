module

public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLastValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentDiagonalRoute

/-!
# An actual swap at a selected same-shore pair in a mixed boundary

A physical cyclic block move brings the selected pair to the final
two positions. The checked unit-swap middle fold acts there. A second
cyclic block move restores the original ordered boundary word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

/-- The colour word with a same-shore pair between a prefix and a suffix. -/
def mixedAdjacentWord (left right : ℕ)
    (pre : Fin left → Bool) (side : Bool)
    (suffix : Fin right → Bool) :
    Fin ((left + 2) + right) → Bool :=
  Fin.append (Fin.append pre (fun _ : Fin 2 => side)) suffix

def mixedAdjacentFrontWord (left right : ℕ)
    (pre : Fin left → Bool) (side : Bool)
    (suffix : Fin right → Bool) :
    Fin (right + (left + 2)) → Bool :=
  Fin.append suffix (Fin.append pre (fun _ : Fin 2 => side))

theorem castFront_first
    (left right : ℕ) (pre : Fin left → Bool) (side : Bool)
    (suffix : Fin right → Bool)
    (hc : right + (left + 2) = (left + right) + 2) :
    (mixedAdjacentFrontWord left right pre side suffix ∘
      Fin.cast hc.symm) (⟨left + right, by omega⟩ : Fin ((left + right) + 2)) =
      side := by
  have hidx : Fin.cast hc.symm
      (⟨left + right, by omega⟩ : Fin ((left + right) + 2)) =
      Fin.natAdd right (Fin.natAdd left (0 : Fin 2)) := Fin.ext (by
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega)
  simp only [Function.comp_apply, hidx, mixedAdjacentFrontWord,
    Fin.append_right]

theorem castFront_last
    (left right : ℕ) (pre : Fin left → Bool) (side : Bool)
    (suffix : Fin right → Bool)
    (hc : right + (left + 2) = (left + right) + 2) :
    (mixedAdjacentFrontWord left right pre side suffix ∘
      Fin.cast hc.symm)
      (⟨left + right + 1, by omega⟩ : Fin ((left + right) + 2)) =
      side := by
  have hidx : Fin.cast hc.symm
      (⟨left + right + 1, by omega⟩ : Fin ((left + right) + 2)) =
      Fin.natAdd right (Fin.natAdd left (1 : Fin 2)) := Fin.ext (by
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega)
  simp only [Function.comp_apply, hidx, mixedAdjacentFrontWord,
    Fin.append_right]

/-- Under an explicitly supplied unit swap, any same-shore adjacent
pair of a mixed boundary can be swapped by an actual planar gadget.
The remaining pre or suffix must contain a port, as required by
the predecessor witness for the two nested closures. -/
def PaletteFormalBoundary.swapAdjacentAtWord
    {palette : Palette F d} {left right : ℕ}
    {pre : Fin left → Bool} {side : Bool}
    {suffix : Fin right → Bool}
    (host : PaletteFormalBoundary palette
      (mixedAdjacentWord left right pre side suffix))
    (hn : 0 < left + right)
    (swap : ActualMixedUnitSwap palette side) :
    PaletteFormalBoundary palette
      (mixedAdjacentWord left right pre side suffix) := by
  let leftWord := Fin.append pre (fun _ : Fin 2 => side)
  let host0 := host.relabelColour
    (show mixedAdjacentWord left right pre side suffix =
      Fin.append leftWord suffix from rfl)
  let rotated := host0.rotateBlockSwap leftWord suffix
  let rotated0 := rotated.relabelColour
    (show Fin.append suffix leftWord =
      mixedAdjacentFrontWord left right pre side suffix from rfl)
  let hc : right + (left + 2) = (left + right) + 2 := by omega
  let front := rotated0.castPortCount hc
  have hfirst : (mixedAdjacentFrontWord left right pre side suffix ∘
      Fin.cast hc.symm) (⟨left + right, by omega⟩ : Fin ((left + right) + 2)) =
      side := castFront_first left right pre side suffix hc
  have hlast : (mixedAdjacentFrontWord left right pre side suffix ∘
      Fin.cast hc.symm)
      (⟨left + right + 1, by omega⟩ : Fin ((left + right) + 2)) =
      side := castFront_last left right pre side suffix hc
  let swapped := front.swapLastAtWordExact hn side swap hfirst hlast
  let back := swapped.castPortCount hc.symm
  have hback :
      ((mixedAdjacentFrontWord left right pre side suffix ∘
          Fin.cast hc.symm) ∘ Fin.cast hc) =
        Fin.append suffix leftWord := by
    funext i
    rfl
  let restored := (back.relabelColour hback).rotateBlockSwap suffix leftWord
  exact restored.relabelColour
    (show Fin.append leftWord suffix =
      mixedAdjacentWord left right pre side suffix from rfl)

/-- The explicit permutation induced by the two physical cut moves
and the local last-pair swap. -/
def mixedAdjacentSwapAssignment (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    Fin ((left + 2) + right) → Domain d :=
  let hc : right + (left + 2) = (left + right) + 2 := by omega
  fun i =>
    swapLastAssignment (left + right)
      ((assignment ∘ finAddFlip) ∘ Fin.cast hc.symm)
      (Fin.cast hc (finAddFlip i))

/-- The actual mixed-boundary gadget has the exact value of its
explicit cyclically conjugated port transposition. -/
theorem PaletteFormalBoundary.sourceValue_swapAdjacentAtWord
    {palette : Palette F d} {left right : ℕ}
    {pre : Fin left → Bool} {side : Bool}
    {suffix : Fin right → Bool}
    (host : PaletteFormalBoundary palette
      (mixedAdjacentWord left right pre side suffix))
    (hn : 0 < left + right)
    (swap : ActualMixedUnitSwap palette side)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    (host.swapAdjacentAtWord hn swap).sourceValue assignment =
      host.sourceValue
        (mixedAdjacentSwapAssignment left right assignment) := by
  unfold PaletteFormalBoundary.swapAdjacentAtWord
  dsimp only
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateBlockSwap,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  dsimp only
  rw [PaletteFormalBoundary.sourceValue_swapLastAtWordExact,
    PaletteFormalBoundary.sourceValue_castPortCount]
  dsimp only
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateBlockSwap,
    PaletteFormalBoundary.sourceValue_relabelColour]
  rfl

/-- The cyclic conjugation is exactly the ordinary adjacent
transposition on the selected two numerical coordinates. -/
theorem mixedAdjacentSwapAssignment_eq_adjacentSwapAssignment
    (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    mixedAdjacentSwapAssignment left right assignment =
      adjacentSwapAssignment left right assignment := by
  funext i
  refine Fin.addCases (fun head => ?_) (fun tail => ?_) i
  · refine Fin.addCases (fun before => ?_) (fun pair => ?_) head
    · simp [mixedAdjacentSwapAssignment, swapLastAssignment_apply,
        adjacentSwapAssignment, adjacentLeftColours,
        adjacentPairColours, adjacentRightColours]
      have h0 : right + before.val ≠ left + right := by omega
      have h1 : right + before.val ≠ left + right + 1 := by omega
      simp [h0, h1]
    · fin_cases pair
      · simp [mixedAdjacentSwapAssignment, swapLastAssignment_apply,
          adjacentSwapAssignment, adjacentLeftColours,
          adjacentPairColours, adjacentRightColours]
        have h0 : right + left = left + right := by omega
        rw [ite_eq_left h0]
        congr 1
        apply Fin.ext
        rw [finAddFlip_apply_mk_right (by omega)]
        simp
        omega
      · simp [mixedAdjacentSwapAssignment, swapLastAssignment_apply,
          adjacentSwapAssignment, adjacentLeftColours,
          adjacentPairColours, adjacentRightColours]
        have h0 : right + (left + 1) ≠ left + right := by omega
        have h1 : right + (left + 1) = left + right + 1 := by omega
        rw [ite_eq_right h0, ite_eq_left h1]
        congr 1
  · simp [mixedAdjacentSwapAssignment, swapLastAssignment_apply,
      adjacentSwapAssignment, adjacentLeftColours,
      adjacentPairColours, adjacentRightColours]
    have h0 : tail.val ≠ left + right := by omega
    have h1 : tail.val ≠ left + right + 1 := by omega
    simp [h0, h1]

/-- The cyclic construction has exactly the usual adjacent
transposition value, with no scalar factor. -/
theorem PaletteFormalBoundary.sourceValue_swapAdjacentAtWord_standard
    {palette : Palette F d} {left right : ℕ}
    {pre : Fin left → Bool} {side : Bool}
    {suffix : Fin right → Bool}
    (host : PaletteFormalBoundary palette
      (mixedAdjacentWord left right pre side suffix))
    (hn : 0 < left + right)
    (swap : ActualMixedUnitSwap palette side)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    (host.swapAdjacentAtWord hn swap).sourceValue assignment =
      host.sourceValue (adjacentSwapAssignment left right assignment) := by
  rw [host.sourceValue_swapAdjacentAtWord hn swap assignment,
    mixedAdjacentSwapAssignment_eq_adjacentSwapAssignment]

/-- The prefix of a colour word before the pair. -/
def mixedAdjacentPrefix (left right : ℕ)
    (word : Fin ((left + 2) + right) → Bool) :
    Fin left → Bool :=
  fun i => word (Fin.castAdd right (Fin.castAdd 2 i))

/-- The suffix of a colour word after the pair. -/
def mixedAdjacentSuffix (left right : ℕ)
    (word : Fin ((left + 2) + right) → Bool) :
    Fin right → Bool :=
  fun i => word (Fin.natAdd (left + 2) i)

/-- Any concrete word with the selected adjacent pair on one shore
splits into the typed blocks needed by the physical construction. -/
theorem mixedAdjacentWord_of_selected
    (left right : ℕ)
    (word : Fin ((left + 2) + right) → Bool)
    (side : Bool)
    (hfirst : word ⟨left, by omega⟩ = side)
    (hsecond : word ⟨left + 1, by omega⟩ = side) :
    mixedAdjacentWord left right
      (mixedAdjacentPrefix left right word) side
      (mixedAdjacentSuffix left right word) = word := by
  funext i
  refine Fin.addCases (fun head => ?_) (fun tail => ?_) i
  · refine Fin.addCases (fun before => ?_) (fun pair => ?_) head
    · simp [mixedAdjacentWord, mixedAdjacentPrefix]
    · fin_cases pair
      · simp only [mixedAdjacentWord, Fin.append_left,
          Fin.append_right]
        calc
          side = word ⟨left, by omega⟩ := hfirst.symm
          _ = word _ := congrArg word (Fin.ext rfl)
      · simp only [mixedAdjacentWord, Fin.append_left,
          Fin.append_right]
        calc
          side = word ⟨left + 1, by omega⟩ := hsecond.symm
          _ = word _ := congrArg word (Fin.ext rfl)
  · simp [mixedAdjacentWord, mixedAdjacentSuffix]

/-- Actual adjacent transposition of a selected same-shore pair in
an arbitrary mixed boundary word. The result has the identical
palette colour certificate and full numerical boundary order. -/
def PaletteFormalBoundary.swapAdjacentMixed
    {palette : Palette F d} {left right : ℕ}
    {word : Fin ((left + 2) + right) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < left + right) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨left, by omega⟩ = side)
    (hsecond : word ⟨left + 1, by omega⟩ = side) :
    PaletteFormalBoundary palette word := by
  let pre := mixedAdjacentPrefix left right word
  let suffix := mixedAdjacentSuffix left right word
  have hword : mixedAdjacentWord left right pre side suffix = word :=
    mixedAdjacentWord_of_selected left right word side hfirst hsecond
  let host0 := host.relabelColour hword.symm
  let swapped := host0.swapAdjacentAtWord hn swap
  exact swapped.relabelColour hword

/-- Swapping two adjacent ports of the same side gives a boundary whose value at an assignment is
    the host value at the assignment with those two entries swapped. -/
theorem PaletteFormalBoundary.sourceValue_swapAdjacentMixed
    {palette : Palette F d} {left right : ℕ}
    {word : Fin ((left + 2) + right) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < left + right) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨left, by omega⟩ = side)
    (hsecond : word ⟨left + 1, by omega⟩ = side)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    (host.swapAdjacentMixed hn side swap hfirst hsecond).sourceValue
        assignment =
      host.sourceValue (adjacentSwapAssignment left right assignment) := by
  unfold PaletteFormalBoundary.swapAdjacentMixed
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_swapAdjacentAtWord_standard,
    PaletteFormalBoundary.sourceValue_relabelColour]

end SymPlGH.Bridge
