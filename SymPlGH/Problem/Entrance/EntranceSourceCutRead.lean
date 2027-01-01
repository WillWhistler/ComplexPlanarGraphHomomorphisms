module

public import SymPlGH.Problem.Entrance.EntranceLiteralSourceShore

/-!
# The original coordinates of a selected source cut

A source cut comparison keeps the ordered printed lanes and their
shores, and identifies the original occupied coordinates and chart
gauge. This is a read of one incidence, before sewing any coupons.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open scoped Matrix BigOperators

/-- Read the selected original source encoding in the coordinates
of its named occurrence on the old coupon. -/
structure EntranceSourceCutRead {l r n m : ℕ} {X Y : Type}
    (printed : Fin n → Bool) (localWord : Fin m → Bool)
    (ambient : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (localChart : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ)
    (firstGauge localGauge : ℂˣ) where
  width : n = m
  coordinates : X ≃ Y
  word : ∀ i : Fin m, printed (Fin.cast width.symm i) = localWord i
  gauge : firstGauge = localGauge
  chart : ∀ pin a, ambient pin a = localChart (pin ∘ Fin.cast width.symm) (coordinates a)

/-- A source assignment reads its occupied column through the
same original lane ordinals and the given coordinate equivalence. -/
theorem EntranceSourceCutRead.mulVec {l r n m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {printed : Fin n → Bool} {localWord : Fin m → Bool}
    {ambient : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {localChart : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ}
    {firstGauge localGauge : ℂˣ}
    (read : EntranceSourceCutRead printed localWord ambient localChart firstGauge localGauge)
    (column : Y → ℂ) (pin : Fin n → Fin l ⊕ Fin r) :
    (ambient *ᵥ (column ∘ read.coordinates)) pin =
      (localChart *ᵥ column) (pin ∘ Fin.cast read.width.symm) := by
  rw [Matrix.mulVec_apply,Matrix.mulVec_apply,dotProduct,dotProduct]
  calc
    _ = ∑ a : X, localChart (pin ∘ Fin.cast read.width.symm) (read.coordinates a) * column (read.coordinates a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (· * column (read.coordinates a)) (read.chart pin a)
    _ = _ := read.coordinates.sum_comp (fun a => localChart (pin ∘ Fin.cast read.width.symm) a * column a)

end SymPlGH.TwoSorted.NativeSourceOneRoster
