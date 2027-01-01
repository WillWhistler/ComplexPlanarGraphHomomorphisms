module

public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition
public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Occupied passage charts on the original numbered cuts

The numbering of two intervals is their ordered product.
Lift the supported table from those numberings without
changing the physical colours on either shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J X Y : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

omit [Fintype I] [Fintype J] in
/-- The two original coordinate inclusions form the inclusion of their ordered product. -/
theorem physicalPinChart_returnAppendPins
    (i : I ↪ (Fin a → Colour)) (j : J ↪ (Fin b → Colour)) :
    physicalPinChart (returnAppendPins i j) = orderedProductChart (physicalPinChart i) (physicalPinChart j) := by
  ext x ⟨s,t⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv a b).surjective x
  change (if Fin.append x y = Fin.append (i s) (j t) then (1 : ℂ) else 0) =
    (physicalPinChart i ⊗ₖ physicalPinChart j) ((Fin.appendEquiv a b).symm (Fin.appendEquiv a b (x,y))) (s,t)
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
  have same : Fin.append x y = Fin.append (i s) (j t) ↔ x = i s ∧ y = j t :=
    (Fin.appendEquiv a b).injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq x y (i s) (j t)))
  simp only [same, physicalPinChart, Matrix.of_apply]
  by_cases hx : x = i s <;> by_cases hy : y = j t <;> simp [hx, hy]

/-- The ordered product of two included charts is included by the product numbering. -/
theorem orderedProductChart_numbered
    (i : I ↪ (Fin a → Colour)) (j : J ↪ (Fin b → Colour))
    (A : Matrix I X ℂ) (B : Matrix J Y ℂ) :
    orderedProductChart (physicalPinChart i * A) (physicalPinChart j * B) =
      physicalPinChart (returnAppendPins i j) * (A ⊗ₖ B) := by
  rw [physicalPinChart_returnAppendPins]
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

variable [Fintype X] [DecidableEq I]

/-- A passage at the numbered chart is the full supported marked table
on the original input and output words. -/
theorem MarkedRectangularOperator.table_map_numberedCarrierPassage
    (G : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u)
      (Fin.append p q) (Fin.append q p))
    (host : I ↪ (Fin a → Colour)) (packet : J ↪ (Fin b → Colour))
    (hostComplete : ∀ x, (∀ j, shoreSide (x j) = u j) → x ∈ Set.range host)
    (packetComplete : ∀ x, (∀ j, shoreSide (x j) = v j) → x ∈ Set.range packet)
    (embed : P.field.K →+* ℂ) (A : Matrix J X ℂ)
    (M : Matrix (X × I) (I × X) ℂ) (s : P.field.K)
    (read : (G.table.submatrix (returnAppendPins packet host) (returnAppendPins host packet)).map embed =
      embed s • transportCodePassage A M) :
    let H := physicalPinChart host
    let K := physicalPinChart packet * A
    G.table.map embed = embed s • (orderedProductChart K H * M * (orderedProductChart H K)ᴴ) := by
  intro H K
  have left : orderedProductChart H K =
      physicalPinChart (returnAppendPins host packet) * ((1 : Matrix I I ℂ) ⊗ₖ A) := by
    simpa only [Matrix.mul_one] using orderedProductChart_numbered host packet (1 : Matrix I I ℂ) A
  have right : orderedProductChart K H =
      physicalPinChart (returnAppendPins packet host) * (A ⊗ₖ (1 : Matrix I I ℂ)) := by
    simpa only [Matrix.mul_one] using orderedProductChart_numbered packet host A (1 : Matrix I I ℂ)
  rw [left, right]
  apply G.table_map_numberedCode _ _
    (returnAppendPins_complete host packet hostComplete packetComplete)
    (returnAppendPins_complete packet host packetComplete hostComplete) embed
    ((1 : Matrix I I ℂ) ⊗ₖ A) (A ⊗ₖ (1 : Matrix I I ℂ)) M s
  simpa only [transportCodePassage, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using read

end SymPlGH.TwoSorted
