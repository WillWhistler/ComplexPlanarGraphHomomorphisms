module

public import SymPlGH.Problem.Ordinary.OrdinaryPairedCodeSymmetry
public import SymPlGH.Core.Code.CodeProjectionExchangeNaturality
public import SymPlGH.Core.Code.CodeProjectionReaderSlide
public import SymPlGH.Literature.CodeDiagramNativeVacuum

/-!
# The original cup, supported pair and reader across the ambient code

These equations hold the code carrier fixed while the ambient
generators move. The physical paired passage compresses to the
two reverse code half-passages. The original cap of the reader
acts on that same compressed carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Kronecker Classical

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

local notation "Pair" => V × V
local notation "I" => (1 : Matrix V V ℂ)
local notation "Iᵃ" => (1 : Matrix A A ℂ)

end SymPlGH
