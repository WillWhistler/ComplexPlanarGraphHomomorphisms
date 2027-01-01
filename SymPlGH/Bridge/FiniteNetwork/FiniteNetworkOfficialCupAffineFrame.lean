module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkRawOneCupFlags
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairForce

/-!
# Physical row frame for the affine stage of the cup solver

The affine stage receives the official input together with every
printed local tuple row and its exact mass-one flag. The row scanner
reads the rational cup witness using the physical occurrence count.
Both the input and the output use their complete bit encodings.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

abbrev QL_finiteNetworkOfficialCupAffineFrame := listBitEncoding ratBitEncoding
abbrev N_finiteNetworkOfficialCupAffineFrame := natBitEncoding
abbrev FiniteNetworkOfficialCupAffineFrame.LN := listBitEncoding N_finiteNetworkOfficialCupAffineFrame
open FiniteNetworkOfficialCupAffineFrame
abbrev Row_finiteNetworkOfficialCupAffineFrame := prodBitEncoding N_finiteNetworkOfficialCupAffineFrame LN
abbrev FiniteNetworkOfficialCupAffineFrame.TaggedRow := prodBitEncoding Row_finiteNetworkOfficialCupAffineFrame boolBitEncoding
abbrev FiniteNetworkOfficialCupAffineFrame.Flags := listBitEncoding TaggedRow

/-- The complete, physically framed input of an affine-system
assembler after the rational cup witness has been scanned. -/
abbrev FiniteNetworkCupAffineFrame {d : ℕ} (P : Presentation d) :=
  PlaneInput P × List ((ℕ × List ℕ) × Bool)

/-- The bit encoding of `FiniteNetworkCupAffineFrame P`. -/
noncomputable abbrev finiteNetworkCupAffineFrameEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FiniteNetworkCupAffineFrame P) :=
  prodBitEncoding (planeInputBitEncoding P) Flags

/-- Compile a fixed exact palette's physical tuple rows and the
supplied rational cup witness into the retained official input and
the full row-flag frame. The program is total on malformed witnesses. -/
noncomputable def finiteNetworkOfficialCupAffineFrameProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (PlaneInput P × List ℚ)
      (FiniteNetworkCupAffineFrame P)
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineFrame)
      (finiteNetworkCupAffineFrameEncoding P) := by
  let I := prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineFrame
  let plane : Program _ (PlaneInput P) I
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineFrame
  let witness : Program _ (List ℚ) I QL_finiteNetworkOfficialCupAffineFrame :=
    projectSecond (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineFrame
  let raw : Program _ FiniteNetworkFlagRawInput I
      finiteNetworkFlagRawInputEncoding :=
    (finiteNetworkReducedDomainsRawProgram.comp
      (finiteNetworkFixedPaletteDomainsProgram P tables)).comp plane
  let flags : Program _ (List ((ℕ × List ℕ) × Bool)) I Flags :=
    finiteNetworkPooledWitnessFlagsProgram.comp
      (raw.fanout witness)
  exact plane.fanout flags

/-- The affine frame program computes the row frame for the affine stage from the cup witness. -/
@[simp] theorem finiteNetworkOfficialCupAffineFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupAffineFrameProgram P tables).run
        (input, witness) =
      (input, finiteNetworkPooledWitnessFlagsProgram.run
        (finiteNetworkReducedDomainsRaw
          ((finiteNetworkFixedPaletteDomainsProgram P tables).run input),
          witness)) := by
  simp [finiteNetworkOfficialCupAffineFrameProgram]

end SymPlGH.Bridge
