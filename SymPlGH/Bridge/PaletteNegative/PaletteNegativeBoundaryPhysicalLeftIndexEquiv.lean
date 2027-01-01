module

public import Mathlib.Tactic

/-!
# Exact index permutation for interleaving inserted left rows

The physical host prints all gadget left rows before its free-circle
rows. The mixed CSP writer puts each occurrence's circles immediately
after its gadget rows. This equivalence identifies the actual numeric
index of each base, gadget, and circle row. It is independent of the
row values and works for zero-width blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Index of an original left row in the physical roster. -/
def separatedBaseLeftIndex (base k gadget circle : ℕ)
    (index : Fin base) : Fin (base + k * gadget + k * circle) :=
  (finCongr (Nat.add_assoc base (k * gadget) (k * circle))).symm
    (finSumFinEquiv (Sum.inl index))

/-- Index of an inserted gadget left row in the physical roster. -/
def separatedGadgetLeftIndex (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin gadget) :
    Fin (base + k * gadget + k * circle) :=
  (finCongr (Nat.add_assoc base (k * gadget) (k * circle))).symm
    (finSumFinEquiv
      (Sum.inr (finSumFinEquiv
        (Sum.inl (finProdFinEquiv (occurrence, slot))))))

/-- Index of a free-circle row in the physical roster. -/
def separatedCircleLeftIndex (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin circle) :
    Fin (base + k * gadget + k * circle) :=
  (finCongr (Nat.add_assoc base (k * gadget) (k * circle))).symm
    (finSumFinEquiv
      (Sum.inr (finSumFinEquiv
        (Sum.inr (finProdFinEquiv (occurrence, slot))))))

/-- Reorder the final left rows from physical block order to mixed
writer order, preserving the order within every gadget and circle
block. -/
def separatedToInterleavedLeftIndex
    (base k gadget circle : ℕ) :
    Fin (base + k * gadget + k * circle) ≃
      Fin (base + k * (gadget + circle)) :=
  let split : Fin (base + k * gadget + k * circle) ≃
      Fin base ⊕ ((Fin k × Fin gadget) ⊕ (Fin k × Fin circle)) :=
    (finCongr (Nat.add_assoc base (k * gadget) (k * circle))).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (finSumFinEquiv.symm.trans
            (Equiv.sumCongr finProdFinEquiv.symm
              finProdFinEquiv.symm))))
  let interleave :
      (Fin base ⊕ ((Fin k × Fin gadget) ⊕ (Fin k × Fin circle))) ≃
        Fin base ⊕ (Fin k × (Fin gadget ⊕ Fin circle)) :=
    Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodSumDistrib _ _ _).symm
  let join :
      (Fin base ⊕ (Fin k × (Fin gadget ⊕ Fin circle))) ≃
        Fin (base + k * (gadget + circle)) :=
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans
        finProdFinEquiv)).trans finSumFinEquiv
  split.trans (interleave.trans join)

/-- Converting a base left row from the separated to the interleaved order gives the left summand
    `Sum.inl index`. -/
theorem separatedToInterleavedLeftIndex_base
    (base k gadget circle : ℕ) (index : Fin base) :
    separatedToInterleavedLeftIndex base k gadget circle
      (separatedBaseLeftIndex base k gadget circle index) =
        finSumFinEquiv (Sum.inl index) := by
  simp [separatedToInterleavedLeftIndex,
    separatedBaseLeftIndex]

/-- Converting a gadget row from the separated to the interleaved order sends slot `slot` of
    occurrence `occurrence` to the gadget part of that occurrence's block. -/
theorem separatedToInterleavedLeftIndex_gadget
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin gadget) :
    separatedToInterleavedLeftIndex base k gadget circle
      (separatedGadgetLeftIndex base k gadget circle
        occurrence slot) =
      finSumFinEquiv (Sum.inr
        (finProdFinEquiv
          (occurrence, finSumFinEquiv (Sum.inl slot)))) := by
  simp [separatedToInterleavedLeftIndex,
    separatedGadgetLeftIndex]

/-- Converting a circle row from the separated to the interleaved order sends slot `slot` of
    occurrence `occurrence` to the circle part of that occurrence's block. -/
theorem separatedToInterleavedLeftIndex_circle
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin circle) :
    separatedToInterleavedLeftIndex base k gadget circle
      (separatedCircleLeftIndex base k gadget circle
        occurrence slot) =
      finSumFinEquiv (Sum.inr
        (finProdFinEquiv
          (occurrence, finSumFinEquiv (Sum.inr slot)))) := by
  simp [separatedToInterleavedLeftIndex,
    separatedCircleLeftIndex]

/-- The separated index of the base left row `index` has value `index.val`. -/
theorem separatedBaseLeftIndex_val
    (base k gadget circle : ℕ) (index : Fin base) :
    (separatedBaseLeftIndex base k gadget circle index).val =
      index.val := by
  simp [separatedBaseLeftIndex]

/-- The separated index of slot `slot` of gadget occurrence `occurrence` has value `base +
    occurrence * gadget + slot`. -/
theorem separatedGadgetLeftIndex_val
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin gadget) :
    (separatedGadgetLeftIndex base k gadget circle
      occurrence slot).val =
      base + occurrence.val * gadget + slot.val := by
  simp [separatedGadgetLeftIndex, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]

/-- The separated index of slot `slot` of circle occurrence `occurrence` has value `base + k *
    gadget + occurrence * circle + slot`. -/
theorem separatedCircleLeftIndex_val
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin circle) :
    (separatedCircleLeftIndex base k gadget circle
      occurrence slot).val =
      base + k * gadget + occurrence.val * circle + slot.val := by
  simp [separatedCircleLeftIndex, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Converting a base left row from the separated to the interleaved order keeps its value
    `index.val`. -/
theorem separatedToInterleavedLeftIndex_base_val
    (base k gadget circle : ℕ) (index : Fin base) :
    (separatedToInterleavedLeftIndex base k gadget circle
      (separatedBaseLeftIndex base k gadget circle index)).val =
        index.val := by
  rw [separatedToInterleavedLeftIndex_base]
  simp

/-- In the interleaved order, slot `slot` of gadget occurrence `occurrence` has value `base +
    occurrence * (gadget + circle) + slot`. -/
theorem separatedToInterleavedLeftIndex_gadget_val
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin gadget) :
    (separatedToInterleavedLeftIndex base k gadget circle
      (separatedGadgetLeftIndex base k gadget circle
        occurrence slot)).val =
      base + occurrence.val * (gadget + circle) + slot.val := by
  rw [separatedToInterleavedLeftIndex_gadget]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm,
    Nat.add_left_comm]

/-- In the interleaved order, slot `slot` of circle occurrence `occurrence` has value `base +
    occurrence * (gadget + circle) + gadget + slot`. -/
theorem separatedToInterleavedLeftIndex_circle_val
    (base k gadget circle : ℕ)
    (occurrence : Fin k) (slot : Fin circle) :
    (separatedToInterleavedLeftIndex base k gadget circle
      (separatedCircleLeftIndex base k gadget circle
        occurrence slot)).val =
      base + occurrence.val * (gadget + circle) +
        gadget + slot.val := by
  rw [separatedToInterleavedLeftIndex_circle]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc]

end SymPlGH.Bridge
