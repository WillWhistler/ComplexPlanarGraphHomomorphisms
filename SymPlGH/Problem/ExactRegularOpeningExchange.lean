module

public import SymPlGH.Problem.ExactRegularOpeningBase
public import SymPlGH.Core.Physical.PhysicalRegularCarrierPointProjection

/-!
# Exact equality tests and cable COPY from one exchange

Reindexing a local exchange and multiplying its permutation word
commute with the coefficient embedding. This gives the complete
regular base in the field of the primitive exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (L : ExactFieldPresentation)

local notation "emb" => L.complexEmbedding

variable (exchange : Matrix (Fin 2 → C) (Fin 2 → C) L.K)
variable (square : exchange.map (L.complexEmbedding) * exchange.map (L.complexEmbedding) = 1)
variable (braid : SatisfiesAdjacentBraid (exchange.map L.complexEmbedding))

variable {n : ℕ}

local notation "q" => n+2
local notation "H" => (Fin (n+2) → C)
local notation "R" => exchange.map emb

end SymPlGH.Record
