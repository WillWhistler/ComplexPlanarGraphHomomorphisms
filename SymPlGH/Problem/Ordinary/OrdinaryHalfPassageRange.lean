module

public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassageMarginal
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The finite-type range of the ordinary half-passage

The physical marginal supplies the finite rays needed by the
two-anchor projection theorem. Transport back through the
same product numbering gives the original inclusion slide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Classical Kronecker

variable {C K A : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Field K]

local notation "Pair" => C × C
local notation "One" => Fin 1 → C
local notation "I" => (1 : Matrix C C ℂ)

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

variable {M : Matrix C C K} {embed : K →+* ℂ}

variable [Fintype A]

variable [DecidableEq A]

end SymPlGH
