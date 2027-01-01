module

public import SymPlGH.Problem.Marked.MarkedCorridorAppend

/-!
# Compose a finite ordered family of marked corridor pieces

At each attachment use the two source currents at the common
seam. The newly exposed row keeps the exterior prefix, appends
the next child data, and continues with its outgoing seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- A finite sequence of physically placed pieces in the prescribed
carrier order. The index of each step records the whole exposed
current row before the next seam. -/
inductive MarkedCorridorFamily (b : ℕ) :
    {a : ℕ} → (Fin a → Bool) → (Fin b → Bool) → (Fin (a+b) → R.PortCurrent) → Type
  | start {a : ℕ} {outside : Fin a → Bool} {seam : Fin b → Bool}
      (G : ResidueBoundaryGadget R (Fin.append outside seam)) :
      MarkedCorridorFamily b outside seam G.portCurrent
  | attach {a c : ℕ} {outside : Fin a → Bool} {datum : Fin c → Bool} {outgoing incoming : Fin b → Bool}
      {current : Fin (a+b) → R.PortCurrent}
      (prior : MarkedCorridorFamily b outside incoming current)
      (H : ResidueBoundaryGadget R (corridorChildWord datum outgoing incoming))
      (legal : ∀ j : Fin b,
        R.CurrentNeutral (incoming j) (current (Fin.natAdd a j) + H.portCurrent (Fin.natAdd (c+b) j))) :
      MarkedCorridorFamily b (Fin.append outside datum) outgoing (corridorAppendRow current H.portCurrent)

namespace MarkedCorridorFamily

variable {R} {a b : ℕ} {outside : Fin a → Bool} {seam : Fin b → Bool}
  {current : Fin (a+b) → R.PortCurrent}

/-- Read the entire family by the ordered contractions of its
original child tensors. -/
def tensor (family : MarkedCorridorFamily R b outside seam current) :
    (Fin (a+b) → Fin l ⊕ Fin r) → P.field.K := by
  induction family with
  | start G => exact G.tensor
  | @attach a c _ _ _ _ _ _ H _ read =>
    exact fun pins => boundarySeamContraction read H.tensor (pins ∘ Fin.cast (Nat.add_assoc a c b).symm)

/-- The finite contractions realize one actual marked graph with
the indexed exterior and current rows. -/
def realize (family : MarkedCorridorFamily R b outside seam current) :
    {G : ResidueBoundaryGadget R (Fin.append outside seam) //
      G.portCurrent = current ∧ G.tensor = family.tensor} := by
  induction family with
  | start G => exact ⟨G,rfl,rfl⟩
  | @attach a c _ _ _ incoming _ _ H legal ih =>
    have law : ∀ j : Fin b, R.CurrentNeutral (incoming j) (ih.val.portCurrent (Fin.natAdd a j) +
        H.portCurrent (Fin.natAdd (c+b) j)) := by
      rw [ih.property.1]
      exact legal
    refine ⟨ih.val.appendMarkedCorridor H law,?_,?_⟩
    · rw [ih.val.appendMarkedCorridor_current,ih.property.1]
    · funext pins
      rw [ih.val.appendMarkedCorridor_tensor,ih.property.2]
      rfl

end MarkedCorridorFamily
end SymPlGH.TwoSorted
