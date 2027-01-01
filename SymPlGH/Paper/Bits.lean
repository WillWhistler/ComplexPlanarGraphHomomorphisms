module

public import SymPlGH.Structure.Sheet.Convert

/-!
# Bits and Boolean values

The bits `0, 1` of `Fin 2` and the Boolean values correspond by `SymPlGH.Structure.boolBit` and
`SymPlGH.Structure.bitBool`, `c ↦ (c = 1)`. This file adds the forms of the correspondence in
which the Boolean value of a bit is written `decide (c = 1)`.
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid

theorem boolBit_injective : Function.Injective boolBit :=
  Function.LeftInverse.injective bitBool_boolBit

theorem boolBit_decide (z : Fin 2) : boolBit (decide (z = 1)) = z := by
  fin_cases z <;> rfl

theorem decide_boolBit (b : Bool) : decide (boolBit b = 1) = b := by
  cases b <;> rfl

theorem decide_eq_decide_iff (z z' : Fin 2) : (decide (z = 1) = decide (z' = 1)) ↔ z = z' :=
  bitBool_injective.eq_iff

theorem wordFactor_decide {e : ℕ} (κ : Fin e → ℂ) (s s' : Fin e → Fin 2) :
    wordFactor κ (fun j => decide (s j = 1)) (fun j => decide (s' j = 1)) = gridFactor κ s s' :=
  wordFactor_bitBool κ s s'

end SymPlGH.Paper
