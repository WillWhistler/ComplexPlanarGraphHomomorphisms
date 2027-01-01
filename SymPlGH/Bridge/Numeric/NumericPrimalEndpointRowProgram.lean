module

public import SymPlGH.Bridge.Numeric.NumericPrimalFirstCrossingProgram
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRootedMapFields
public import SymPlGH.Bridge.Map.MapPrimalChildSelectedDart
public import SymPlGH.Bridge.Numeric.NumericUndirectedFirstRemovableRootProgram
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitIdentifierProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid directed endpoints of physical map darts

The ordered rotation and pairing tables determine the vertex before
and after each numbered dart. The row has one entry per rotation-table
frame, making it the physical driver for the first-crossing scan.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev N_numericPrimalEndpointRowProgram := natBitEncoding
abbrev LN_numericPrimalEndpointRowProgram := listBitEncoding N_numericPrimalEndpointRowProgram
abbrev NumericPrimalEndpointRowProgram.Tables := prodBitEncoding LN_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram
open NumericPrimalEndpointRowProgram
abbrev Input_numericPrimalEndpointRowProgram := prodBitEncoding Tables N_numericPrimalEndpointRowProgram
abbrev Edge_numericPrimalEndpointRowProgram := prodBitEncoding N_numericPrimalEndpointRowProgram N_numericPrimalEndpointRowProgram
abbrev NumericPrimalEndpointRowProgram.Edges := listBitEncoding Edge_numericPrimalEndpointRowProgram

/-- Read the canonical vertex IDs at a dart and its paired dart.
Out-of-range table reads retain total numeric semantics. -/
noncomputable def numericPrimalEndpointsAtProgram :
    Program ((List ℕ × List ℕ) × ℕ) (ℕ × ℕ)
      Input_numericPrimalEndpointRowProgram Edge_numericPrimalEndpointRowProgram := by
  let tables : Program _ _ Input_numericPrimalEndpointRowProgram Tables :=
    projectFirst Tables N_numericPrimalEndpointRowProgram
  let dart : Program _ _ Input_numericPrimalEndpointRowProgram N_numericPrimalEndpointRowProgram :=
    projectSecond Tables N_numericPrimalEndpointRowProgram
  let rotation : Program _ _ Input_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram :=
    (projectFirst LN_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram).comp tables
  let pairing : Program _ _ Input_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram :=
    (projectSecond LN_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram).comp tables
  let before := numericOrbitIdentifierProgram.comp
    (rotation.fanout dart)
  let paired := numericMapSuccessorReadProgram.comp
    (pairing.fanout dart)
  let after := numericOrbitIdentifierProgram.comp
    (rotation.fanout paired)
  exact before.fanout after

/-- The endpoints program computes the two vertex identifiers of a dart. -/
@[simp] theorem numericPrimalEndpointsAtProgram_run
    (rotation pairing : List ℕ) (dart : ℕ) :
    numericPrimalEndpointsAtProgram.run
      ((rotation, pairing), dart) =
        (numericOrbitIdentifierProgram.run (rotation, dart),
          numericOrbitIdentifierProgram.run
            (rotation, pairing[dart]?.getD 0)) := by
  simp [numericPrimalEndpointsAtProgram]

/-- Canonical vertex endpoint ID before and after every physical dart,
in dart-number order. -/
noncomputable def numericPrimalEndpointRowProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ))
      Tables Edges := by
  let rotation : Program _ _ Tables LN_numericPrimalEndpointRowProgram :=
    projectFirst LN_numericPrimalEndpointRowProgram LN_numericPrimalEndpointRowProgram
  let darts := numericFramedIndexRowProgram.comp rotation
  exact (retainedWordRow numericPrimalEndpointsAtProgram).comp
    ((Program.identity Tables).fanout darts)

/-- The endpoint row program lists the endpoints of every dart. -/
@[simp] theorem numericPrimalEndpointRowProgram_run
    (rotation pairing : List ℕ) :
    numericPrimalEndpointRowProgram.run
      (rotation, pairing) =
      (List.range rotation.length).map fun dart =>
        (numericOrbitIdentifierProgram.run (rotation, dart),
          numericOrbitIdentifierProgram.run
            (rotation, pairing[dart]?.getD 0)) := by
  simp [numericPrimalEndpointRowProgram]

/-- One source-paid first-crossing query from a proof-free official
numeric code and a supplied reached-vertex row. The ordered physical
rotation and pairing are both printed from the source code. -/
noncomputable def numericRawPrimalFirstCrossingProgram :
    Program (SymPlGH.Statement.NumericCode × List ℕ)
      (Option (ℕ × (ℕ × ℕ)))
      (prodBitEncoding
        SymPlGH.Statement.numericCodeBitEncoding LN_numericPrimalEndpointRowProgram)
      (optionBitEncoding (prodBitEncoding N_numericPrimalEndpointRowProgram Edge_numericPrimalEndpointRowProgram)) := by
  let code : Program _ _ _
      SymPlGH.Statement.numericCodeBitEncoding :=
    projectFirst
      SymPlGH.Statement.numericCodeBitEncoding LN_numericPrimalEndpointRowProgram
  let reached : Program _ _ _ LN_numericPrimalEndpointRowProgram :=
    projectSecond
      SymPlGH.Statement.numericCodeBitEncoding LN_numericPrimalEndpointRowProgram
  let endpoints := numericPrimalEndpointRowProgram.comp
    (numericRawMapTablesProgram.comp code)
  exact numericPrimalFirstCrossingProgram.comp
    (endpoints.fanout reached)

/-- The raw first crossing program runs the first crossing program on the endpoints. -/
@[simp] theorem numericRawPrimalFirstCrossingProgram_run
    (raw : SymPlGH.Statement.NumericCode)
    (reached : List ℕ) :
    numericRawPrimalFirstCrossingProgram.run (raw, reached) =
      numericPrimalFirstCrossingProgram.run
        (numericPrimalEndpointRowProgram.run
          (numericRawRotationTable raw,
            numericRawPairingTable raw),
          reached) := by
  simp [numericRawPrimalFirstCrossingProgram]

end SymPlGH.Bridge
