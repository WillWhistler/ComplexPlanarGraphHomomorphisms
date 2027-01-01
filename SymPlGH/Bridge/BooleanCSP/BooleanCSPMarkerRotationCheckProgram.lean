module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRawCodeTablesProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetPairing
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# Costed rotation comparison for a Boolean CSP marker target

The source word contains the ordered base incidence code and a proposed
public target code. The machine prints the scheduled map's rotation
table from the base and the target's canonical rotation table from its
ordered rows, then compares the two framed lists. Its positive answer
is exactly the remaining geometric equality on a numbered CSP input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPMarkerRotationCheckProgram.N := natBitEncoding
open BooleanCSPMarkerRotationCheckProgram
abbrev BooleanCSPMarkerRotationCheckProgram.LN := listBitEncoding N
private abbrev Rows := prodBitEncoding LN LN
abbrev BooleanCSPMarkerRotationCheckProgram.Input := prodBitEncoding
  rawCodeBitEncoding rawCodeBitEncoding

/-- A source-paid Boolean check of the remaining rotation-table
equation. The input includes both complete ordered raw codes. -/
noncomputable def rawCodeMarkerRotationCheckProgram :
    Program (RawCode × RawCode) Bool Input boolBitEncoding := by
  let base : Program _ RawCode Input rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding rawCodeBitEncoding
  let target : Program _ RawCode Input rawCodeBitEncoding :=
    projectSecond rawCodeBitEncoding rawCodeBitEncoding
  let scheduled : Program _ (List ℕ) Input LN :=
    (projectFirst LN LN).comp
      (rawCodeMarkerFullMapTablesProgram.comp base)
  let canonical : Program _ (List ℕ) Input LN :=
    numericRawRotationTableProgram.comp
      (Gaussian.rawCodeToNumericProgram.comp target)
  exact (equalFramedLists N).comp (canonical.fanout scheduled)

/-- The rotation check program compares the rotation table of the target with that of the marked
    base. -/
@[simp] theorem rawCodeMarkerRotationCheckProgram_run
    (base target : RawCode) :
    rawCodeMarkerRotationCheckProgram.run (base, target) =
      (numericRawRotationTable target.toNumeric ==
        (rawCodeMarkerFullMapTablesProgram.run base).1) := by
  simp [rawCodeMarkerRotationCheckProgram]

end SymPlGH.Bridge
