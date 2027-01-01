module

public import SymPlGH.Diagram.CodeLabelledDisjointUnionDependentMachine
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine
public import SymPlGH.Bridge.Palette.PaletteClosedFrameSemantics

/-!
# Source-paid palette metadata under juxtaposition

Two supplied palette-labelled codes carry their own shore and fixed
signature-index words. The dependent disjoint-union TM2 concatenates
their shape and label tables without recovering labels from signature
values. This is the metadata half of physical juxtaposition.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A standard-TM2 program on the complete public raw-backed pair of
shore/index labelled codes. -/
noncomputable def paletteLabelJuxtaposeProgram :
    Program
      (LabelledCode (fun _ => Bool × ℕ) ×
        LabelledCode (fun _ => Bool × ℕ))
      (LabelledCode (fun _ => Bool × ℕ))
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        closedLabelledRawBackedBitEncoding)
      closedLabelledRawBackedBitEncoding :=
  LabelledCode.disjointUnionDependentProgramRawBacked
    closedVertexLabelEncoding

/-- The juxtaposition program computes the disjoint union of two labelled codes. -/
@[simp] theorem paletteLabelJuxtaposeProgram_run
    (first second : LabelledCode (fun _ => Bool × ℕ)) :
    paletteLabelJuxtaposeProgram.run (first, second) =
      LabelledCode.disjointUnionDependent first second := rfl

/-- Actual certificate juxtaposition retains exactly the two supplied
vertex-label tables in order. -/
theorem PaletteFlagGadget.juxtapose_labelledCode
    {F : Type} [Field F] {d m n : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d m} {second : OrderedGadget F d n}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    (firstCert.juxtapose secondCert).labelledCode =
      LabelledCode.disjointUnionDependent
        firstCert.labelledCode secondCert.labelledCode := by
  rfl

/-- The machine's labelled output is exactly the actual juxtaposition
certificate. In particular its output has physically chosen shores and
palette indices even when multiple indices denote equal signatures. -/
theorem paletteLabelJuxtaposeProgram_actual_run
    {F : Type} [Field F] {d m n : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d m} {second : OrderedGadget F d n}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    paletteLabelJuxtaposeProgram.run
      (firstCert.labelledCode, secondCert.labelledCode) =
      (firstCert.juxtapose secondCert).labelledCode := by
  rw [paletteLabelJuxtaposeProgram_run,
    PaletteFlagGadget.juxtapose_labelledCode]

end SymPlGH.Bridge
