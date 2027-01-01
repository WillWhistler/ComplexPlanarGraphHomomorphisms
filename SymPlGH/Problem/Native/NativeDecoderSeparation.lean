module

public import SymPlGH.Problem.Placed.PlacedDecoderWordOrder
public import SymPlGH.Problem.DecoderGramSeparation

/-!
# The actual separation test for a family of field decoders

The family is read in its given occupied charts. Ordered physical
identification combines its output colours. Its Gram is a known
nonzero scalar times identity exactly for the joint square and
field class separation condition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.Envelope
open SymPlGH.OrderedGraphDisk (blockPins)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (Qbar)
open scoped Matrix Classical BigOperators

variable {l r c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "One" => (fun _ : Fin 1 => side)
local notation "Colour" => Fin l ⊕ Fin r
local notation "embed" => P.field.complexEmbedding

end SymPlGH.TwoSorted.MarkedRectangularOperator
