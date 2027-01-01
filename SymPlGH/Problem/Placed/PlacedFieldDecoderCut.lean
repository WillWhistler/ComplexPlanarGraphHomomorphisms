module

public import SymPlGH.Problem.Placed.PlacedFieldDecoderRead
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The complete ordered decoder cut

The two original controls are two numbered right-shore
colours. Reading their occupied product chart is exactly the
double sum in the decoder definition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Keep the square-control pin first and the field-control
pin second in the product numbering. -/
def decoderControlEmbedding (l r : ℕ) : (Fin r × Fin r) ↪ (Fin 2 → Fin l ⊕ Fin r) where
  toFun x := Fin.append (controlPins x.1) (controlPins x.2)
  inj' := by
    intro x y h
    exact Prod.ext
      (Sum.inr.inj (congrFun h (Fin.castAdd 1 0)))
      (Sum.inr.inj (congrFun h (Fin.natAdd 1 0)))

/-- Every pair of pins on the right control shores lies in the range of the decoder control
    embedding. -/
theorem decoderControlEmbedding_complete
    (pins : Fin 2 → Fin l ⊕ Fin r)
    (typed : ∀ i, shoreSide (pins i) = (Fin.append rightControl rightControl) i) :
    pins ∈ Set.range (decoderControlEmbedding l r) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  have leftType (i : Fin 1) : shoreSide (x i) = true := by
    simpa only [Fin.appendEquiv_apply,Fin.append_left,rightControl] using typed (Fin.castAdd 1 i)
  have rightType (i : Fin 1) : shoreSide (y i) = true := by
    simpa only [Fin.appendEquiv_apply,Fin.append_right,rightControl] using typed (Fin.natAdd 1 i)
  obtain ⟨a,ha⟩ := controlEmbedding_complete x leftType
  obtain ⟨b,hb⟩ := controlEmbedding_complete y rightType
  exact ⟨(a,b),congrArg₂ Fin.append ha hb⟩

variable {p : Fin 1 → R.PortCurrent}
    (W : MarkedRectangularOperator R rightControl rightControl p p)
    (Y : MarkedRectangularOperator R rightControl rightControl (-p) (-p))
    (embed : P.field.K →+* ℂ)
    {J A : Type*}

/-- The occupied decoder is the full typed read followed by the
product of its two input class inclusions. -/
theorem occupiedFieldDecoder_eq_cut (B : Matrix (Fin r) J ℂ) (D : Matrix (Fin r) A ℂ) :
    occupiedFieldDecoder W Y embed B D =
      ((placedFieldDecoder W Y).table.submatrix (controlEmbedding l r) (decoderControlEmbedding l r)).map embed *
        (B ⊗ₖ D) := by
  ext y a
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [occupiedFieldDecoder,Matrix.of_apply,Matrix.map_apply,Matrix.submatrix_apply,
    decoderControlEmbedding,mul_assoc]
  rfl

end SymPlGH.TwoSorted.FieldReaderCycle
