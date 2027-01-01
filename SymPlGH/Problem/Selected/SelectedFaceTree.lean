module

public import SymPlGH.Problem.StencilPathChart

/-!
# Compiling an actual face orbit to an addressed stencil tree

The face successor is read from the encoded rotation and pairing.
Its ordered stencil word feeds the path compiler, including the
representative-first schedule of repeated labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

variable {Tag : Type} {d slots : ℕ}
variable (tagBits : BitEncoding Tag) (defaultStencil : AddressedFaceStencil Tag) (fallback : Fin d)

local notation "Source" => SelectedFaceSource (AddressedFaceStencil Tag)
local notation "SourceBits" => selectedFaceSourceBits (addressedFaceStencilBits tagBits)
local notation "LocalBits" => stencilLocalBits slots d
local notation "Seed" => [fun _ : Fin slots => fallback]
local notation "Choices" => stencilLocalChoices slots d
local notation "Output" => AddressedSharedRecord (StencilLocal slots d) Unit Tag Unit d
local notation "OutputBits" => addressedSharedRecordBits LocalBits unitBitEncoding tagBits unitBitEncoding d

/-- Read the physical face once and print its addressed tree. -/
def selectedFaceStencilTreeProgram : Program Source Output SourceBits OutputBits :=
  (stencilPathRecordProgram tagBits LocalBits Seed Choices d).comp
    (selectedFaceWordProgram (addressedFaceStencilBits tagBits) defaultStencil)

variable (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount)
variable (atDart : Fin code.dartCount → AddressedFaceStencil Tag)

local notation "Faces" => (((numericSuccessorTable code.rotation, numericSuccessorTable code.pairing), start.val), List.ofFn atDart)
local notation "Word" => selectedFaceWord code plane start atDart
local notation "Printed" => Program.run (selectedFaceStencilTreeProgram (slots := slots) tagBits defaultStencil fallback) Faces
local notation "Tree" => stencilPathTree Seed Choices Word
local notation "Occurrences" => stencilPathOccurrences Word

variable {K : Type} [Field K] {width : ℕ}
variable (tables : FixedRecordTables K (StencilLocal slots d) Unit Tag Unit width) (count : Tag → ℕ)
variable (allowedCount : ∀ tag, count tag ≤ slots)
variable (localCount : ∀ i : Fin (selectedFaceWord code plane start atDart).length,
  (selectedFaceWord code plane start atDart)[i].2.length = count (selectedFaceWord code plane start atDart)[i].1)

end SymPlGH.Record
