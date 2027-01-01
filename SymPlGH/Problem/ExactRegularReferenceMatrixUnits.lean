module

public import SymPlGH.Core.AlgebraicRegularReferenceCoordinates
public import SymPlGH.Core.Physical.PhysicalRegularUnitTrace
public import SymPlGH.Problem.ExactRegularOpeningExchange
public import SymPlGH.Problem.CommonPresentationField
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization

/-!
# Algebraic matrix units of the physical reference sector

The primitive exchange gives the support, multiplication and unit
over the source field. Over the algebraic closure their physical
point algebra has split matrix coordinates. All selected matrix units
can be read in the same fixed exact extension of the source field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement (conjugateClosedExactField conjugateClosedExactFieldConj
  conjugateClosedExactFieldConj_complex)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarConj qbarConj_embed conjugateClosedQbarField_mem)
open SymPlGH.CopyPartition
open scoped Classical Matrix

section ExactField

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {project : Matrix X X ℂ} {product : Matrix X (X × X) ℂ} {unit : Matrix X Unit ℂ}

end ExactField

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (F : ExactFieldPresentation) (exchange : Matrix (Fin 2 → C) (Fin 2 → C) F.K)
  (square : exchange.map F.complexEmbedding * exchange.map F.complexEmbedding = 1)
  (braid : SatisfiesAdjacentBraid (exchange.map F.complexEmbedding))

local notation "H" => (Fin (n+2) → C)
local notation "R" => Matrix.map exchange (ExactFieldPresentation.complexEmbedding F)

variable (self : (exchange.map F.complexEmbedding)ᴴ = exchange.map F.complexEmbedding)
  (fix : ∀ c x, exchange.map F.complexEmbedding x (fun _ => c) =
    if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality (exchange.map F.complexEmbedding))
  (flip : SatisfiesCopyUnitFlip (exchange.map F.complexEmbedding))

local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural

end SymPlGH.Record
