module

public import SymPlGH.Problem.Field.FieldChannelAnchors
public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns

/-!
# The actual field channel and its finite-type returns

The normalized complex channel is read from one marked gadget up
to a nonzero exact field scalar. Its return and every positive
serial power use that same four-port physical word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

private abbrev channelWord := MarkedRectangularOperator.neutralChannelWord false

/-- Complete numbering in row/column order for the rotated cut. -/
def fieldChannelNumbering (l r : ℕ) : Fin l × Fin l ↪ (Fin 2 → Fin l ⊕ Fin r) where
  toFun := fieldChannelPins l r
  inj' := by
    intro a b h
    have same := (outputEmbedding l r).injective h
    exact Prod.swap_injective same

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p (fun _ => 0))
  (M : MarkedMirrorPlacement R)
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
  (V : Fin q → Fin q × Fin q → P.field.K) (scale : P.field.K)
  (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * V y x)

include compatible edge left right read in
/-- The normalizing multiplier is a field value, so the read
uses the original native placement. -/
theorem placedConjugateFieldChannel_normalizedTable {mass : ℕ} (positive : 0 < mass) :
    ((placedConjugateFieldChannel F M).table.submatrix
      (fieldChannelNumbering q q) (fieldChannelNumbering q q)).map embed =
      embed (conj scale * scale * (mass : P.field.K)) •
        normalizedGramChannel (fieldChannelFactor embed V) mass := by
  change ((placedConjugateFieldChannel F M).table.submatrix
    (fieldChannelPins q q) (fieldChannelPins q q)).map embed = _
  rw [placedConjugateFieldChannel_table F M embed conj compatible edge left right V scale read,

    normalizedGramChannel,smul_smul]
  simp only [map_mul,map_natCast,mul_assoc,
    mul_inv_cancel₀ (show (mass : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'),mul_one]

end SymPlGH.TwoSorted.FieldReaderCycle
