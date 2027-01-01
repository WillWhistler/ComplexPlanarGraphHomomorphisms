module

public import SymPlGH.Core.OpenReferenceCoringUnits
public import SymPlGH.Problem.ExactOpenReferenceCompletion
public import SymPlGH.Core.OpenedPassageUnitColumns

/-!
# Unit and support equations of the exact host passage

The full passage sees the base unit as a flip. Taking its
supported restriction retains that column and supplies the
two needed inverse and projection equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  (F : ExactFieldPresentation) (conjugate : F.K →+* F.K)

local notation "Id[" A "]" => (1 : Matrix A A F.K)
local notation "emb" => F.complexEmbedding

end SymPlGH.Record
