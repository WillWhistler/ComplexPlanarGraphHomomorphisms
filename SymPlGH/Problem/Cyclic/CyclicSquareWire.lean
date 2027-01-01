module

public import SymPlGH.Problem.Cyclic.CyclicFineWire
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSquareStar
public import SymPlGH.Problem.Marked.MarkedOppositeCut

/-!
# Placed square-range wires at all cyclic half-degrees

The opposite cut of the compensated square star has positive
square current. A positive Schur power places the original square
class projection, including the grade-zero range.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
  (period : ℕ) (wide : 2 ≤ period)
  (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- The literal colour injection used by the two shore cuts. -/
def cyclicShoreColour (side : Bool) (x : Fin q) : Fin q ⊕ Fin q :=
  bif side then .inr x else .inl x

/-- A cyclic shore colour lies on its shore. -/
@[simp] theorem cyclicShoreColour_side (side : Bool) (x : Fin q) : shoreSide (cyclicShoreColour side x) = side := by
  cases side <;> rfl

/-- The cyclic shore colour is injective. -/
theorem cyclicShoreColour_injective (side : Bool) : Function.Injective (cyclicShoreColour (q := q) side) := by
  cases side <;> intro x y same
  · exact Sum.inl.inj same
  · exact Sum.inr.inj same

variable (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
  (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
  (periodic : ∀ x y, H.block x y ^ period = 1)
  (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
  (conj : H.field.K →+* H.field.K)
  (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))

variable (qPositive : 0 < q)

end SymPlGH.TwoSorted
