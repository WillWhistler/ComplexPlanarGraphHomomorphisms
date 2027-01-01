module

public import SymPlGH.Problem.NativeRight.NativeRightFieldDecoderOnEnvelope
public import SymPlGH.Problem.NativeField.NativeFieldReaderLines

/-!
# An even field decoder with its native reader lines

A present marked field fixes the mixed reader, its control
charge and its square class chart. The actual decoder on its
reference word uses the same carried atom chart in both
reader actions and every partner half-braid.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeUniformCodeModel (NativeSaturatedProbePair)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  (C : NativeUniformCodeModel D.residuePalette false (leftFieldHostColours q)
    D.presentation.field.complexEmbedding)

local notation "P" => D.presentation
local notation "R" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord false
local notation "colour" => leftFieldHostColours q
local notation "site" => (fun _ : Fin 1 => false)
local notation "pin" => singleHostNumbering colour
local notation "Atom" => Fin C.split.blockCount
local notation "rightSites[" m "]" => (fun _ : Fin m => true)
local notation "g" => inverseSquareFundamentalCurrent R

end SymPlGH.TwoSorted.FieldReaderCycle
