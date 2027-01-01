module

public import SymPlGH.Problem.Native.NativeLeftFieldDecoderOnEnvelope
public import SymPlGH.Problem.EvenChargeFieldClasses

/-!
# The left decoder of an even marked field

Left raw type supplies the mirrored square and field class
charts. The field range is the occupied right-host chart of
the literal mixed reader. The square word uses the original
right reference, and the decoder returns a neutral left site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "embed" => P.field.complexEmbedding
local notation "g" => inverseSquareFundamentalCurrent R
local notation "h" => leftSquareFundamentalCurrent R
local notation "leftSites[" m "]" => (fun _ : Fin m => false)
local notation "rightSites[" m "]" => (fun _ : Fin m => true)

end SymPlGH.TwoSorted.FieldReaderCycle
