module

public import SymPlGH.Problem.Native.NativeAtomReaderNaturality

/-!
# Reader-line input on a supplied saturated current

Both literal readers are evaluated in the same occupied chart.
Their normalized slot actions are rank-one projections, and
the partner's actual passage intertwines their two input orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "number" => physicalMatrixProductPins colour

end SymPlGH.TwoSorted.NativeUniformCodeModel
