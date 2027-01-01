module

public import SymPlGH.Core.Finite.FiniteCoordinatePartition

/-!
# Ordering a finite set of coordinates before one selected coordinate

A finite table can be reordered as fixed coordinates, one selected
coordinate and a hidden suffix. The explicit equivalence lets a
singleton-column support theorem act on an arbitrary table cell.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

variable {arity : ℕ}

/-- Partition the coordinates into a finite fixed set, one selected
cell and all other cells. -/
noncomputable def singletonCellPartition
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed) :
    FiniteCoordinatePartition (Fin arity) where
  left i := i ∈ fixed
  right i := i = cell
  disjoint := by
    intro i ⟨hfixed, heq⟩
    subst i
    exact hcell hfixed

/-- The singleton cell partition has one right coordinate. -/
theorem singletonCellPartition_rightCard
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed) :
    Fintype.card
      (singletonCellPartition fixed cell hcell).Right = 1 := by
  let partition := singletonCellPartition fixed cell hcell
  have hunique (i : partition.Right) : i.1 = cell :=
    i.property
  haveI : Subsingleton partition.Right := by
    constructor
    intro first second
    apply Subtype.ext
    exact (hunique first).trans (hunique second).symm
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨cell, rfl⟩, fun _ => Subsingleton.elim _ _⟩

/-- Number the fixed coordinates first, the selected cell next and
all remaining coordinates last. -/
noncomputable def singletonCellOrder
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed) :
    Fin (((Fintype.card
      (singletonCellPartition fixed cell hcell).Left) + 1) +
        Fintype.card
          (singletonCellPartition fixed cell hcell).Hidden) ≃
      Fin arity := by
  let partition := singletonCellPartition fixed cell hcell
  have hright : Fintype.card partition.Right = 1 :=
    singletonCellPartition_rightCard fixed cell hcell
  let a := Fintype.card partition.Left
  let c := Fintype.card partition.Hidden
  let cast : Fin ((a + 1) + c) ≃
      Fin ((a + Fintype.card partition.Right) + c) :=
    finCongr (by rw [hright])
  exact cast.trans partition.orderedEquiv

/-- Every first-block coordinate names a member of the fixed set. -/
theorem singletonCellOrder_left_mem
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed)
    (i : Fin
      (Fintype.card
        (singletonCellPartition fixed cell hcell).Left)) :
    singletonCellOrder fixed cell hcell
      (Fin.castAdd
        (Fintype.card
          (singletonCellPartition fixed cell hcell).Hidden)
        (Fin.castAdd 1 i)) ∈ fixed := by
  let partition := singletonCellPartition fixed cell hcell
  have hright : Fintype.card partition.Right = 1 :=
    singletonCellPartition_rightCard fixed cell hcell
  have hindex :
      singletonCellOrder fixed cell hcell
        (Fin.castAdd
          (Fintype.card partition.Hidden)
          (Fin.castAdd 1 i)) =
        partition.orderedEquiv
          (Fin.castAdd
            (Fintype.card partition.Hidden)
            (Fin.castAdd
              (Fintype.card partition.Right) i)) := by
    unfold singletonCellOrder
    dsimp only [Equiv.trans_apply, finCongr_apply]
    congr 1
  rw [hindex, partition.orderedEquiv_left]
  exact ((Fintype.equivFin partition.Left).symm i).property

/-- Every fixed coordinate appears in the first block of the
singleton ordering. -/
theorem singletonCellOrder_left_surj
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed)
    (i : Fin arity)
    (hi : i ∈ fixed) :
    ∃ j : Fin
      (Fintype.card
        (singletonCellPartition fixed cell hcell).Left),
      singletonCellOrder fixed cell hcell
        (Fin.castAdd
          (Fintype.card
            (singletonCellPartition fixed cell hcell).Hidden)
          (Fin.castAdd 1 j)) = i := by
  let partition := singletonCellPartition fixed cell hcell
  let entry : partition.Left := ⟨i, hi⟩
  let j := Fintype.equivFin partition.Left entry
  refine ⟨j, ?_⟩
  have hright : Fintype.card partition.Right = 1 :=
    singletonCellPartition_rightCard fixed cell hcell
  have hindex :
      singletonCellOrder fixed cell hcell
        (Fin.castAdd
          (Fintype.card partition.Hidden)
          (Fin.castAdd 1 j)) =
        partition.orderedEquiv
          (Fin.castAdd
            (Fintype.card partition.Hidden)
            (Fin.castAdd
              (Fintype.card partition.Right) j)) := by
    unfold singletonCellOrder
    dsimp only [Equiv.trans_apply, finCongr_apply]
    congr 1
  rw [hindex, partition.orderedEquiv_left]
  simp [j, entry]

/-- The selected coordinate occupies the singleton slot immediately
after the fixed block. -/
theorem singletonCellOrder_selected
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed) :
    singletonCellOrder fixed cell hcell
      (Fin.castAdd
        (Fintype.card
          (singletonCellPartition fixed cell hcell).Hidden)
        (Fin.natAdd
          (Fintype.card
            (singletonCellPartition fixed cell hcell).Left)
          (0 : Fin 1))) = cell := by
  let partition := singletonCellPartition fixed cell hcell
  have hright : Fintype.card partition.Right = 1 :=
    singletonCellPartition_rightCard fixed cell hcell
  let ri : Fin (Fintype.card partition.Right) :=
    Fin.cast hright.symm (0 : Fin 1)
  have hindex :
      singletonCellOrder fixed cell hcell
        (Fin.castAdd
          (Fintype.card partition.Hidden)
          (Fin.natAdd
            (Fintype.card partition.Left)
            (0 : Fin 1))) =
        partition.orderedEquiv
          (Fin.castAdd
            (Fintype.card partition.Hidden)
            (Fin.natAdd
              (Fintype.card partition.Left) ri)) := by
    unfold singletonCellOrder
    dsimp only [Equiv.trans_apply, finCongr_apply]
    congr 1
  rw [hindex, partition.orderedEquiv_right]
  exact ((Fintype.equivFin partition.Right).symm ri).property

end SymPlGH
