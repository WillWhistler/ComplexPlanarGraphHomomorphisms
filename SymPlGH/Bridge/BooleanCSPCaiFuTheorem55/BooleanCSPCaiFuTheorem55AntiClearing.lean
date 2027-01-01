module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55SecondPairNormalized
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54SecondStage
/-!
# Anti-diagonal shape through the paid Lemma 5.4 chain

The second-pair branch starts with an anti-diagonal inner block. Both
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
of an anti-diagonal ordered inner block. -/
theorem caiFuFourNormalizeVacuum_innerAntiDiagonal
    (table : (Fin 4 → Fin 2) → K)
    (hanti : CaiFuFourInnerAntiDiagonal table) :
    CaiFuFourInnerAntiDiagonal (caiFuFourNormalizeVacuum table) := by
  rcases hanti with ⟨h00, h11⟩
  constructor
  · change (table ![0,0,0,0])⁻¹ * table ![0,1,1,0] = 0
    rw [h00, mul_zero]
  · change (table ![0,0,0,0])⁻¹ * table ![1,0,0,1] = 0
    rw [h11, mul_zero]

end

end SymPlGH.Bridge
