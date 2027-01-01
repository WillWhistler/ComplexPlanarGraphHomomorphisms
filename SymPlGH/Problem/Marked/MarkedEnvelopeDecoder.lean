module

public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# A placed decoder on an occupied envelope

Sew the marked adjoint of a carrier inclusion to its decoder.
The compressed read keeps the occupied target projection at the
original ordered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {I J A B : Type*} [Fintype I] [Fintype A]

local notation "Colour" => Fin l ⊕ Fin r

/-- The typed seam gives the exact envelope-relative decoder. The mate
acts on the whole physical target by the adjoint of its occupied chart. -/
theorem table_decoderAfterEnvelope
    (E : MarkedRectangularOperator R u v p q) (D : MarkedRectangularOperator R u w p s)
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (middle : I ↪ (Fin a → Colour)) (input : J → Fin b → Colour) (output : B → Fin c → Colour)
    (complete : ∀ pins, (∀ i, shoreSide (pins i) = u i) → pins ∈ Set.range middle)
    (source : Matrix I A ℂ) (target : Matrix J A ℂ) (decoded : Matrix B A ℂ)
    (envelopeScale decoderScale : ℂ)
    (envelope : (E.table.submatrix input middle).map embed = envelopeScale • (target*sourceᴴ))
    (decoder : (D.table.submatrix output middle).map embed * source = decoderScale • decoded) :
    (((E.adjoint M).series D).table.submatrix output input).map embed =
      (star envelopeScale * decoderScale) • (decoded*targetᴴ) := by
  have mate : ((E.adjoint M).table.submatrix middle input).map embed =
      ((E.table.submatrix input middle).map embed)ᴴ := by
    rw [← Matrix.submatrix_map,E.table_map_adjoint M embed edge left right,
      ← Matrix.conjTranspose_submatrix,Matrix.submatrix_map]
  rw [table_series_submatrix _ _ input middle output complete,Matrix.map_mul,mate,envelope,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul,← Matrix.mul_assoc,decoder,Matrix.smul_mul,smul_smul]

end SymPlGH.TwoSorted.MarkedRectangularOperator
