module

public import SymPlGH.Core.CopyUnitPlacement
public import SymPlGH.Core.AdjacentSlideRight

/-!
# Sliding a wire past COPY units

Each successive exchange involves one occupied port and a unit
port. The full slide therefore carries the occupied ports
forward and leaves the values of the padding units unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv

variable {I : Type*} {width : ℕ}

/-- The pad has an input wire at the given position. -/
def CopyPadOccupies (f : I ↪ Fin width) (position : ℕ) : Prop :=
  ∃ i, (f i).val = position

/-- A position is occupied exactly when it lies in the range of the embedding. -/
theorem copyPadOccupies_iff_mem_range (f : I ↪ Fin width) (position : Fin width) :
    CopyPadOccupies f position.val ↔ position ∈ Set.range f := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩

private theorem copyPadOccupies_after_slide_end {start length : ℕ} (inside : start + length < width)
    (f : I ↪ Fin width) :
    CopyPadOccupies (f.trans (adjacentSlideRight start length inside).toEmbedding) (start + length) ↔
      CopyPadOccupies f start := by
  apply exists_congr
  intro i
  change (adjacentSlideRight start length inside (f i)).val = start + length ↔ (f i).val = start
  rw [adjacentSlideRight_val]
  split_ifs <;> omega

private theorem copyPadOccupies_after_slide_next {start length : ℕ} (inside : start + length < width)
    (f : I ↪ Fin width) :
    CopyPadOccupies (f.trans (adjacentSlideRight start length inside).toEmbedding) (start + length + 1) ↔
      CopyPadOccupies f (start + length + 1) := by
  apply exists_congr
  intro i
  change (adjacentSlideRight start length inside (f i)).val = start + length + 1 ↔
    (f i).val = start + length + 1
  rw [adjacentSlideRight_val]
  split_ifs <;> omega

variable {C : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation (n := n) R square braid

include flip in
/-- A slide crossing only unit and live pairs transports the COPY
pad along the slide's permutation. -/
theorem physicalAdjacentSlideRight_copyUnitPad {start length : ℕ}
    (inside : start + length < n + 1) (f : I ↪ Fin (n + 1))
    (contacts : ∀ t, t < length →
      (CopyPadOccupies f start ∧ ¬ CopyPadOccupies f (start + t + 1)) ∨
      (¬ CopyPadOccupies f start ∧ CopyPadOccupies f (start + t + 1))) :
    ρ (adjacentSlideRight start length inside) * copyUnitPad (C := C) f =
      copyUnitPad (f.trans (adjacentSlideRight start length inside).toEmbedding) := by
  induction length with
  | zero =>
    rw [adjacentSlideRight, map_one, Matrix.one_mul]
    rfl
  | succ length ih =>
    let previousInside : start + length < n + 1 := by omega
    let previous := adjacentSlideRight start length previousInside
    let g := f.trans previous.toEmbedding
    let i : Fin n := ⟨start + length, by omega⟩
    let p := adjacentWirePorts i
    have previousRead : ρ previous * copyUnitPad (C := C) f = copyUnitPad g :=
      ih previousInside (fun t ht => contacts t (by omega))
    have first : p 0 = i.castSucc := Fin.ext rfl
    have second : p 1 = i.succ := Fin.ext rfl
    have step : adjacentSlideRight start (length + 1) inside = adjacentSwap i * previous := rfl
    have layout : (g.trans (swap (p 0) (p 1)).toEmbedding) =
        f.trans (adjacentSlideRight start (length + 1) inside).toEmbedding := by
      rw [step, adjacentSwap, ← first, ← second]
      rfl
    have leftRead : p 0 ∈ Set.range g ↔ CopyPadOccupies f start := by
      rw [← copyPadOccupies_iff_mem_range]
      change CopyPadOccupies (f.trans previous.toEmbedding) (start + length) ↔ _
      exact copyPadOccupies_after_slide_end previousInside f
    have rightRead : p 1 ∈ Set.range g ↔ CopyPadOccupies f (start + length + 1) := by
      rw [← copyPadOccupies_iff_mem_range]
      change CopyPadOccupies (f.trans previous.toEmbedding) (start + length + 1) ↔ _
      exact copyPadOccupies_after_slide_next previousInside f
    rw [step, map_mul, Matrix.mul_assoc, previousRead, physicalExchangeRepresentation_swap, ← step, ← layout]
    change localizeMatrix p R * copyUnitPad g = copyUnitPad (g.trans (swap (p 0) (p 1)).toEmbedding)
    rcases contacts length (by omega) with ⟨left, emptyRight⟩ | ⟨emptyLeft, right⟩
    · obtain ⟨live, h⟩ := leftRead.2 left
      exact localizeMatrix_mul_copyUnitPad_reverse R square flip g p live h
        (fun hr => emptyRight (rightRead.1 hr))
    · obtain ⟨live, h⟩ := rightRead.2 right
      exact localizeMatrix_mul_copyUnitPad R flip g p live h
        (fun hl => emptyLeft (leftRead.1 hl))

end SymPlGH.CopyPartition
