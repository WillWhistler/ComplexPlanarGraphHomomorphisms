module

public import SymPlGH.Problem.Selected.SelectedUnaryTransposedOperators
public import SymPlGH.Problem.NativeField.NativeFieldReaderLines

/-!
# The fixed anchored resources for a family of field readers

All marks on one shore use the same expectation, atom numbering,
vacuum probe and neutral wire. Both directions of the selected unary
comparison preserve the normalized anchored family, including on the
exchanged shore names used by the left decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftFieldHostColours)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "site" => (fun _ : Fin 1 => false)
local notation "host" => neutralChannelWord false
local notation "colour" => leftFieldHostColours q
local notation "pin" => singleHostNumbering colour

/-- A fixed physical code, vacuum passage and identity wire used by
all field decoders in the chosen reader. -/
structure NativeFieldReaderResources (R : ResiduePalette P) where
  code : NativeUniformCodeModel R false colour P.field.complexEmbedding
  vacuum : Fin code.split.blockCount
  probe : NativeProbePlacement R colour P.field.complexEmbedding false host (code.physicalCodeAtomProbeChart vacuum)
  vacuumRead : ∀ a, passageBlock probe.passage vacuum a = code.split.codeAtom a
  vacuumFilter : ∀ h a, passageBlock probe.passage h a * code.split.codeAtom a =
    if h = vacuum then code.split.codeAtom a else 0
  wire : MarkedRectangularOperator R site site 0 0
  scale : P.field.K
  scaleLive : scale ≠ 0
  identity : ∀ i j : Fin q, wire.table (pin i) (pin j) = if i = j then scale else 0

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Augmented" => PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots
local notation "S" => PlacedUnaryPalette.residuePalette Augmented
local notation "embed" => P.field.complexEmbedding

end SelectedUnaryBank
end SymPlGH.TwoSorted
