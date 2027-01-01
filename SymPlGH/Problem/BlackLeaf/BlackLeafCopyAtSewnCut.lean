module

public import SymPlGH.Problem.BlackLeaf.BlackLeafCopySuffix
public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenSewnOwner

/-!
# Read the COPY suffix from the issued detached norm record
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

variable {Kind : Type} {a w cols d : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "Operand" => NativeNormOperand Kind a w
local notation "OperandBits" => nativeNormOperandBits (a := a) (w := w) kindBits
local notation "COPY" p => blackLeafGroupedOwnerRow (a := a) kinds ports (Prod.fst p) (Prod.snd p)

attribute [local irreducible] blackLeafFrozenSortedStackProgram blackLeafFrozenSewnOwnerProgram
  blackLeafPairedOwnerProgram blackLeafCommonOwnerScopeProgram blackLeafCopySuffixProgram

end SymPlGH.Record
