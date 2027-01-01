module

public import SymPlGH.Core.CopyUnitPadTensor
public import SymPlGH.Core.CopyUnitSlide
public import SymPlGH.Core.CableGroupingRecursion

/-!
# The live ports of a grouped cable

For either selected block the consecutive slide moves its live
ports to the old prefix and to the corresponding final port. The
same slide keeps the last wire of the other block at the end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv
open scoped Classical

/-- Select either of the two grouped blocks of a double cable. -/
def groupedCableBlockEmbedding (q : ℕ) (right : Bool) : Fin q ↪ Fin (q + q) :=
  if right then Fin.natAddEmb q else Fin.castAddEmb q

/-- The block embedding occupies the positions `q ≤ i < 2q` on the right side and `i < q` on the
    left side. -/
theorem copyPadOccupies_groupedCableBlockEmbedding (q : ℕ) (right : Bool) (i : ℕ) :
    CopyPadOccupies (groupedCableBlockEmbedding q right) i ↔
      if right then q ≤ i ∧ i < q + q else i < q := by
  cases right
  · change (∃ j : Fin q, j.val = i) ↔ i < q
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro lt
      exact ⟨⟨i, lt⟩, rfl⟩
  · change (∃ j : Fin q, q + j.val = i) ↔ q ≤ i ∧ i < q + q
    constructor
    · rintro ⟨j, rfl⟩
      have := j.isLt
      omega
    · intro bounds
      refine ⟨⟨i - q, by omega⟩, ?_⟩
      change q + (i - q) = i
      omega

/-- For every `t < q`, exactly one of the positions `q` and `q + t + 1` is occupied by the grouped
    block embedding of size `q + 1`. -/
theorem groupedCableBlockEmbedding_slide_contacts (q : ℕ) (right : Bool) :
    ∀ t, t < q →
      (CopyPadOccupies (groupedCableBlockEmbedding (q + 1) right) q ∧
        ¬ CopyPadOccupies (groupedCableBlockEmbedding (q + 1) right) (q + t + 1)) ∨
      (¬ CopyPadOccupies (groupedCableBlockEmbedding (q + 1) right) q ∧
        CopyPadOccupies (groupedCableBlockEmbedding (q + 1) right) (q + t + 1)) := by
  intro t lt
  simp only [copyPadOccupies_groupedCableBlockEmbedding]
  cases right
  · simp
  · simp; omega

/-- During the recursive ungrouping slide, the live block splits
into the old live block and a live wire in the final pair. -/
theorem groupedCableBlockEmbedding_slide (q : ℕ) (right : Bool)
    (h : (q + q) + 2 = (q + 1) + (q + 1)) :
    (groupedCableBlockEmbedding (q + 1) right).trans
        (adjacentSlideRight q q (by omega : q + q < (q + 1) + (q + 1))).toEmbedding =
      (appendPadEmbedding (groupedCableBlockEmbedding q right) (groupedCableBlockEmbedding 1 right)).trans
        (finCongr h).toEmbedding := by
  apply Function.Embedding.ext
  intro k
  apply Fin.ext
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · change (adjacentSlideRight q q (by omega) (groupedCableBlockEmbedding (q + 1) right (j.castAdd 1))).val =
      (appendPadEmbedding (groupedCableBlockEmbedding q right) (groupedCableBlockEmbedding 1 right)
        (j.castAdd 1)).val
    rw [appendPadEmbedding_left, adjacentSlideRight_val]
    have bound := j.isLt
    cases right <;> simp [groupedCableBlockEmbedding] <;> split_ifs <;> omega
  · change (adjacentSlideRight q q (by omega) (groupedCableBlockEmbedding (q + 1) right (Fin.natAdd q j))).val =
      (appendPadEmbedding (groupedCableBlockEmbedding q right) (groupedCableBlockEmbedding 1 right)
        (Fin.natAdd q j)).val
    rw [appendPadEmbedding_right, adjacentSlideRight_val]
    have zero : j.val = 0 := by have := j.isLt; omega
    cases right
    · change (if q + j.val = q then q + q else
          if q < q + j.val ∧ q + j.val ≤ q + q then q + j.val - 1 else q + j.val) =
        q + q + j.val
      simp
    · change (if (q + 1) + (q + j.val) = q then q + q else
          if q < (q + 1) + (q + j.val) ∧ (q + 1) + (q + j.val) ≤ q + q
            then (q + 1) + (q + j.val) - 1 else (q + 1) + (q + j.val)) =
        q + q + (1 + j.val)
      rw [zero]
      split_ifs <;> omega

/-- Keep the first cable and only the final wire of the other cable. -/
def groupedCableFirstAndLastEmbedding (n : ℕ) :
    Fin ((n + 1) + 1) ↪ Fin ((n + 1) + (n + 1)) :=
  appendPadEmbedding (Function.Embedding.refl (Fin (n + 1)))
    ⟨fun _ : Fin 1 => Fin.last n, by intro a b _; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩

/-- The first-and-last embedding occupies the positions `i < n + 1` and the position `2n + 1`. -/
theorem copyPadOccupies_groupedCableFirstAndLastEmbedding (n i : ℕ) :
    CopyPadOccupies (groupedCableFirstAndLastEmbedding n) i ↔ i < n + 1 ∨ i = (n + 1) + n := by
  constructor
  · rintro ⟨p, h⟩
    refine Fin.addCases (fun a => ?_) (fun b => ?_) p h
    · unfold groupedCableFirstAndLastEmbedding
      rw [appendPadEmbedding_left]
      intro equal
      exact Or.inl (by rw [← equal]; exact a.isLt)
    · unfold groupedCableFirstAndLastEmbedding
      rw [appendPadEmbedding_right]
      intro equal
      exact Or.inr equal.symm
  · rintro (left | right)
    · refine ⟨(⟨i, left⟩ : Fin (n + 1)).castAdd 1, ?_⟩
      rw [groupedCableFirstAndLastEmbedding, appendPadEmbedding_left]
      rfl
    · refine ⟨Fin.natAdd (n + 1) (0 : Fin 1), ?_⟩
      rw [groupedCableFirstAndLastEmbedding, appendPadEmbedding_right]
      exact right.symm

/-- For every `t < q`, exactly one of the positions `q` and `q + t + 1` is occupied by the
    first-and-last embedding of size `q`. -/
theorem groupedCableFirstAndLastEmbedding_slide_contacts (q : ℕ) :
    ∀ t, t < q →
      (CopyPadOccupies (groupedCableFirstAndLastEmbedding q) q ∧
        ¬ CopyPadOccupies (groupedCableFirstAndLastEmbedding q) (q + t + 1)) ∨
      (¬ CopyPadOccupies (groupedCableFirstAndLastEmbedding q) q ∧
        CopyPadOccupies (groupedCableFirstAndLastEmbedding q) (q + t + 1)) := by
  intro t lt
  simp only [copyPadOccupies_groupedCableFirstAndLastEmbedding]
  omega

/-- When the final wire is also live, both final ports survive
the recursive slide. -/
theorem groupedCableFirstAndLastEmbedding_slide (q : ℕ)
    (h : (q + q) + 2 = (q + 1) + (q + 1)) :
    (groupedCableFirstAndLastEmbedding q).trans
        (adjacentSlideRight q q (by omega : q + q < (q + 1) + (q + 1))).toEmbedding =
      (appendPadEmbedding (groupedCableBlockEmbedding q false) (Function.Embedding.refl (Fin 2))).trans
        (finCongr h).toEmbedding := by
  apply Function.Embedding.ext
  intro k
  apply Fin.ext
  refine Fin.addCases (m := q) (n := 2) (fun j => ?_) (fun j => ?_) k
  · change (adjacentSlideRight q q (by omega) (groupedCableFirstAndLastEmbedding q (j.castAdd 2))).val =
      (appendPadEmbedding (groupedCableBlockEmbedding q false) (Function.Embedding.refl (Fin 2))
        (j.castAdd 2)).val
    have read : (j.castAdd 2) = (j.castAdd 1).castAdd 1 := Fin.ext rfl
    rw [appendPadEmbedding_left, read, groupedCableFirstAndLastEmbedding, appendPadEmbedding_left,
      adjacentSlideRight_val]
    have bound := j.isLt
    simp [groupedCableBlockEmbedding]
    split_ifs <;> omega
  · change (adjacentSlideRight q q (by omega) (groupedCableFirstAndLastEmbedding q (Fin.natAdd q j))).val =
      (appendPadEmbedding (groupedCableBlockEmbedding q false) (Function.Embedding.refl (Fin 2))
        (Fin.natAdd q j)).val
    rw [appendPadEmbedding_right]
    fin_cases j
    · change (adjacentSlideRight q q (by omega)
          (groupedCableFirstAndLastEmbedding q ((Fin.last q).castAdd 1))).val = q + q + 0
      rw [groupedCableFirstAndLastEmbedding, appendPadEmbedding_left, adjacentSlideRight_val]
      simp
    · change (adjacentSlideRight q q (by omega)
          (groupedCableFirstAndLastEmbedding q (Fin.natAdd (q + 1) (0 : Fin 1)))).val = q + q + 1
      rw [groupedCableFirstAndLastEmbedding, appendPadEmbedding_right, adjacentSlideRight_val]
      change (if (q + 1) + q = q then q + q else
          if q < (q + 1) + q ∧ (q + 1) + q ≤ q + q then (q + 1) + q - 1 else (q + 1) + q) =
        q + q + 1
      split_ifs <;> omega

end SymPlGH.CopyPartition
