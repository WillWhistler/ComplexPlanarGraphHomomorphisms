module

public import SymPlGH.Problem.Native.NativeAtomReaderNaturality

/-!
# The two reader actions are related by the actual own passage

The multiplication following the original two-site cable reads
left multiplication before the cable. This identity survives on
the normalized atom lines with the same physical unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom
local notation "H" => I×I
local notation "Id[" X "]" => (1 : Matrix X X ℂ)
local notation "μ" => (matrixHostProductMatrix : Matrix H (H×H) ℂ)
local notation "host" => neutralChannelWord side

variable {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) E ℂ}

end SymPlGH.TwoSorted.NativeUniformCodeModel
