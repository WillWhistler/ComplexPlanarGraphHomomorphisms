module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSinglePinRawCode
public import SymPlGH.Statement.DisjointUnion
public import SymPlGH.Bridge.Palette.PaletteExtension
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane
public import SymPlGH.Source.Map.MapMarkerLeafAttachment
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightPortCongruence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotation
public import SymPlGH.Bridge.MarkerLeafNumericStepProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort
public import SymPlGH.Bridge.MarkerLeafNumericOldRotation
public import SymPlGH.Bridge.MarkerLeafCanonicalPairing
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSelectedLeafSchedule
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRawCodeTablesProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Paid map-table writer for one ordered forced-one pin

The input is the public RawCode and the old edge at the selected
left row's final port. The standard-TM2 program reads both canonical
base-map tables from the code, doubles the encoded edge ID, prints a
singleton leaf-control frame, and runs the physical numeric surgery.
The selected-row certificate is proof data, not an uncharged oracle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Source
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuSinglePinMapTablesProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuSinglePinMapTablesProgram := listBitEncoding N_booleanCSPCaiFuSinglePinMapTablesProgram
abbrev Rows_booleanCSPCaiFuSinglePinMapTablesProgram := prodBitEncoding LN_booleanCSPCaiFuSinglePinMapTablesProgram LN_booleanCSPCaiFuSinglePinMapTablesProgram
abbrev BooleanCSPCaiFuSinglePinMapTablesProgram.Control := prodBitEncoding boolBitEncoding N_booleanCSPCaiFuSinglePinMapTablesProgram
open BooleanCSPCaiFuSinglePinMapTablesProgram
abbrev Input_booleanCSPCaiFuSinglePinMapTablesProgram := prodBitEncoding rawCodeBitEncoding N_booleanCSPCaiFuSinglePinMapTablesProgram

/-- A paid physical-table printer using an encoded old edge ID.
On malformed inputs it still prints a total table word. -/
noncomputable def caiFuSinglePinMapTablesProgram :
    Program (RawCode × ℕ) (List ℕ × List ℕ) Input_booleanCSPCaiFuSinglePinMapTablesProgram Rows_booleanCSPCaiFuSinglePinMapTablesProgram := by
  let code : Program _ RawCode Input_booleanCSPCaiFuSinglePinMapTablesProgram rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding N_booleanCSPCaiFuSinglePinMapTablesProgram
  let edge : Program _ ℕ Input_booleanCSPCaiFuSinglePinMapTablesProgram N_booleanCSPCaiFuSinglePinMapTablesProgram :=
    projectSecond rawCodeBitEncoding N_booleanCSPCaiFuSinglePinMapTablesProgram
  let doubled : Program _ ℕ Input_booleanCSPCaiFuSinglePinMapTablesProgram N_booleanCSPCaiFuSinglePinMapTablesProgram :=
    add.comp (edge.fanout edge)
  let enabled : Program _ Bool Input_booleanCSPCaiFuSinglePinMapTablesProgram boolBitEncoding :=
    constant Input_booleanCSPCaiFuSinglePinMapTablesProgram boolBitEncoding true
  let control : Program _ (Bool × ℕ) Input_booleanCSPCaiFuSinglePinMapTablesProgram Control :=
    enabled.fanout doubled
  let controls : Program _ (List (Bool × ℕ)) Input_booleanCSPCaiFuSinglePinMapTablesProgram
      (listBitEncoding Control) :=
    (singletonFramedList Control).comp control
  let baseTables : Program _ (List ℕ × List ℕ) Input_booleanCSPCaiFuSinglePinMapTablesProgram Rows_booleanCSPCaiFuSinglePinMapTablesProgram :=
    (numericRawMapTablesProgram.comp
      Gaussian.rawCodeToNumericProgram).comp code
  exact markerLeafNumericSourceProgram.comp
    (baseTables.fanout controls)

/-- The single pin map tables program computes the leaf tables from the rotation and pairing
    tables. -/
@[simp] theorem caiFuSinglePinMapTablesProgram_run
    (base : RawCode) (edge : ℕ) :
    caiFuSinglePinMapTablesProgram.run (base, edge) =
      markerLeafNumericSourceProgram.run
        ((numericRawRotationTable base.toNumeric,
          numericRawPairingTable base.toNumeric),
          [(true, 2 * edge)]) := by
  simp [caiFuSinglePinMapTablesProgram]
  simp only [two_mul]

end SymPlGH.Bridge
