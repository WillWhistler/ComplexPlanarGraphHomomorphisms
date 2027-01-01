module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55AntiClearing

/-!
# Diagonal inner shape through the paid Lemma 5.4 chain

The middle-pair branch starts with a diagonal inner block. Both
three-copy outer-clearing stages preserve that shape. In the
exceptional first stage the vacuum is rescaled before the second
triple; this scalar normalization also preserves the shape.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

noncomputable section


variable {K : Type} [Field K]

/-- Projective vacuum normalization preserves the two zero entries
of a diagonal ordered inner block. -/
theorem caiFuFourNormalizeVacuum_innerDiagonal
    (table : (Fin 4 → Fin 2) → K)
    (hDiagonal : CaiFuFourInnerDiagonal table) :
    CaiFuFourInnerDiagonal (caiFuFourNormalizeVacuum table) := by
  rcases hDiagonal with ⟨h01, h10⟩
  constructor
  · change (table ![0,0,0,0])⁻¹ * table ![0,1,0,1] = 0
    rw [h01, mul_zero]
  · change (table ![0,0,0,0])⁻¹ * table ![1,0,1,0] = 0
    rw [h10, mul_zero]

end

end SymPlGH.Bridge
