module

public import SymPlGH.Problem.FixedFieldBalancedChildProduct
public import SymPlGH.Core.RegularExtraWireProjection

/-!
# The exact regular base from its physical equality tests

The fixed-field tests inherit the commutativity of the physical
tests. Their distinct-tuple projection and the adjoint of the
cable COPY then give the exact matrix of the regular base product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition
open scoped Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)
variable (L : ExactFieldPresentation) (conjugate : L.K →+* L.K)

local notation "H" => (Fin (n+2) → C)
local notation "emb" => L.complexEmbedding
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

end SymPlGH.Record
