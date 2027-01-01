module

public import SymPlGH.Problem.Native.NativeLeftDecoderAtEvenCharge
public import SymPlGH.Problem.Native.NativeLeftFieldReaderLines

/-!
# The left decoder and its reference readers

The left mark supplies both raw decoder classes. The chosen
mirrored reader carries the field chart, while the original
square source carries the square chart to the common right word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeUniformCodeModel (NativeSaturatedProbePair)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  (C : NativeUniformCodeModel D.transpose.residuePalette false (leftFieldHostColours q)
    D.transpose.presentation.field.complexEmbedding)

local notation "P" => D.presentation
local notation "R" => D.residuePalette
local notation "Q" => D.transpose.presentation
local notation "S" => D.transpose.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord false
local notation "colour" => leftFieldHostColours q
local notation "pin" => singleHostNumbering colour
local notation "Atom" => Fin C.split.blockCount
local notation "leftSites[" m "]" => (fun _ : Fin m => false)
local notation "rightSites[" m "]" => (fun _ : Fin m => true)
local notation "g" => inverseSquareFundamentalCurrent R

end SymPlGH.TwoSorted.FieldReaderCycle
