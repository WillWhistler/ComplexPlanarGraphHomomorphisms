module

public import SymPlGH.Problem.Ordinary.OrdinaryCodePairCut
public import SymPlGH.Core.Physical.PhysicalDoubleCodePassage

/-!
# The literal ordinary exchange of two paired carriers

The middle crossing keeps the two outer numbered sites. Two
disjoint crossings form the second layer. The final middle
crossing restores the pair order on the opposite cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ}

local notation "Wire" => Matrix (Fin 1 → C) (Fin 1 → C) ℂ
local notation "Pair" => C × C
local notation "Slots" => Fin 2 → C

end SymPlGH
