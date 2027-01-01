module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTailAtLeastThreeShrink
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSelectedDeletionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneTableScaleProductType

/-!
# The incompatible-type shrink as an actual planar source row

The algebraic three-weight deletion picks one tail port and one
available unary weight. The selected-port collar realizes that
deletion on a named right source row. Its cyclic remaining order is
the exact order supplied to the checked nonproduct shrink theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The cyclic order of the actual planar selected-port deletion,
expressed as an ordered table on the surviving physical ports. -/
noncomputable def caiFuSelectedReducedTable
    (P : Presentation 2) {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (removed : Fin n) (weight : P.K) :
    (Fin n → Fin 2) → P.K :=
  fun bits => caiFuDeletePortUnary
    (original
      (bits ((caiFuSelectedReducedOrder n removed).symm none)))
    removed weight
    (fun port => bits
      ((caiFuSelectedReducedOrder n removed).symm (some port)))

end SymPlGH.Bridge
