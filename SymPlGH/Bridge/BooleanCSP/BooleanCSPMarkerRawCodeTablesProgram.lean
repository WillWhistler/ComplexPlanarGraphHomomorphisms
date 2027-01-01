module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerMapTablesProgram
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram

/-!
# Source-paid marker map tables from the ordered incidence code

The ordered bipartite source code determines its canonical rotation and
edge pairing. The numeric row-port scanner prints those tables,
and the marker-control fold then prints the enlarged map tables. The
planar incidence certificate is used only to identify the output with
the schedule-built map, not as additional machine input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPMarkerRawCodeTablesProgram.N := natBitEncoding
open BooleanCSPMarkerRawCodeTablesProgram
abbrev BooleanCSPMarkerRawCodeTablesProgram.LN := listBitEncoding N
abbrev BooleanCSPMarkerRawCodeTablesProgram.Rows := prodBitEncoding LN LN

/-- Print both canonical base-map tables from the raw incidence word,
then apply the source-paid marker surgery controls. -/
noncomputable def rawCodeMarkerFullMapTablesProgram :
    Program RawCode (List ℕ × List ℕ)
      rawCodeBitEncoding Rows := by
  let raw : Program RawCode RawCode rawCodeBitEncoding
      rawCodeBitEncoding := Program.identity rawCodeBitEncoding
  let base : Program RawCode (List ℕ × List ℕ)
      rawCodeBitEncoding Rows :=
    numericRawMapTablesProgram.comp Gaussian.rawCodeToNumericProgram
  exact rawCodeMarkerMapTablesProgram.comp (raw.fanout base)

/-- The full map tables program starts from the rotation and pairing tables of the code. -/
@[simp] theorem rawCodeMarkerFullMapTablesProgram_run
    (raw : RawCode) :
    rawCodeMarkerFullMapTablesProgram.run raw =
      rawCodeMarkerMapTablesProgram.run
        (raw, (numericRawRotationTable raw.toNumeric,
          numericRawPairingTable raw.toNumeric)) := by
  simp [rawCodeMarkerFullMapTablesProgram]

end SymPlGH.Bridge
