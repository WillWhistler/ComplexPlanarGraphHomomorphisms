module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramFine

/-!
# The host carrier of a fine cut has coordinates

The carrier host unit is nonzero (`cUnit_ne_zero`, `carrier_tensor_ne_zero`), so the carrier of the host has a
coordinate: `card_cHost_pos`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The carrier of the host has a coordinate.** -/
theorem card_cHost_pos : 0 < Fintype.card c.cHost.Y := by
  have hu : c.cHostUnit ≠ 0 :=
    c.leftUnitor_inv_comp_ne_zero (c.carrier_tensor_ne_zero (c.cUnit_ne_zero true) (c.cUnit_ne_zero false))
  rcases Nat.eq_zero_or_pos (Fintype.card c.cHost.Y) with h | h
  · haveI : IsEmpty c.cHost.Y := Fintype.card_eq_zero_iff.mp h
    exact absurd (PassedCarrier.hom_ext (Matrix.ext fun i _ => isEmptyElim i)) hu
  · exact h

end FineCut

end SymPlGH.Evaluation.Odd.Fine
