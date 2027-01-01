module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourMatchgateDeterminant
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap

/-!
# The diagonal alternative in the sparse crossed case

An adjacent unit equality cap reads the two equal-state fibres of
the original four-port boundary. The determinant test forces a
nonzero top entry when the crossed coefficient product vanishes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Capping the last two ports of a homogeneous four-port source
with opposite-shore unit EQ₂ sums its equal-state fibres. -/
theorem caiFuFourEqualityCapLast_value (side : Bool)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => side))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => !side))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (x y : Fin 2) :
    (PaletteFormalBoundary.attachOppositeBinaryCapLast 2 side source wire).sourceValue ![x,y] =
      source.sourceValue ![x,y,0,0] + source.sourceValue ![x,y,1,1] := by
  rw [PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  let term (bits : Fin 2 → Fin 2) :=
    source.sourceValue (rectangularOperatorAssignment 2 2 bits ![x,y]) *
      wire.sourceValue (rectangularOperatorAssignment 2 0 Fin.elim0 bits)
  change (∑ bits : Fin 2 → Fin 2, term bits) = _
  have reorder : (∑ bits : Fin 2 → Fin 2, term bits) =
      ∑ pair : Fin 2 × Fin 2, term ![pair.1,pair.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro bits
    change term bits = term ![bits 0,bits 1]
    congr 1
    funext i
    fin_cases i <;> rfl
  have termValue (a b : Fin 2) :
      term ![a,b] = if a = b then source.sourceValue ![x,y,a,a] else 0 := by
    have sourceWord : rectangularOperatorAssignment 2 2 ![a,b] ![x,y] = ![x,y,b,a] := by
      funext i
      fin_cases i <;> rfl
    have wireWord : rectangularOperatorAssignment 2 0 Fin.elim0 ![a,b] = ![a,b] := by
      funext i
      fin_cases i <;> rfl
    dsimp only [term]
    rw [sourceWord, wireWord, wireValue]
    split_ifs with equal
    · subst b
      rw [mul_one]
    · rw [mul_zero]
  rw [reorder, Fintype.sum_prod_type]
  simp [termValue, Fin.sum_univ_two]

/-- The sparse crossed nonmatchgate with vanishing crossed product
gives either right EQ₄ or a right diagonal with nonzero ratio outside
the fourth roots. Both outputs are actual original-shore boundaries. -/
theorem caiFuTheorem57SparseCross_copyOrDiagonal [CharZero K]
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 0)
    (h0110 : source.sourceValue ![0,1,1,0] = 0)
    (h1001 : source.sourceValue ![1,0,0,1] = 0)
    (h1100 : source.sourceValue ![1,1,0,0] = 0)
    (cross : source.sourceValue ![0,1,0,1] * source.sourceValue ![1,0,1,0] = 0)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    (∃ copy : PaletteFormalBoundary palette (fun _ : Fin 4 => false),
      copy.sourceValue = (caiFuCopySignature (F := K) 4).table) ∨
    (∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      let ratio := source.sourceValue ![1,1,1,1]
      ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧ ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then 1 else ratio) else 0) := by
  have rowEven := CaiFuCoefficientEvenParity.actual_even_bits source even
  by_cases fourth : source.sourceValue ![1,1,1,1] ^ 4 = 1
  · exact Or.inl (caiFuTheorem57SparseCross_exists_rightCopyFour source wire wireValue rowEven
      vacuum h0011 h0110 h1001 h1100 cross fourth)
  · have topNonzero : source.sourceValue ![1,1,1,1] ≠ 0 := by
      intro zero
      apply outside
      apply (caiFuActualEvenFour_matchgate_iff_determinants source even vacuum).mpr
      rw [zero, h0011, h1100, h0110, h1001, cross]
      simp
    refine Or.inr ⟨PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false source wire, topNonzero, fourth, ?_⟩
    intro x y
    rw [caiFuFourEqualityCapLast_value false source wire wireValue]
    fin_cases x <;> fin_cases y <;>
      simp [vacuum, h0011, h1100, rowEven ![0,1,0,0] (by decide), rowEven ![1,0,0,0] (by decide),
        rowEven ![0,1,1,1] (by decide), rowEven ![1,0,1,1] (by decide)]

end SymPlGH.Bridge
