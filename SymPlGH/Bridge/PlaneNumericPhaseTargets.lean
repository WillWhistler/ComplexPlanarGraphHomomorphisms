module

public import SymPlGH.Bridge.PlaneNumericPhaseMachine
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityRowsMachine

/-!
Numeric phase targets on the raw code: the source-ordered list of darts on the two bipartite shores
and the standard polynomial-time TM2 programs computing it from the physical port records.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planeNumericPhaseTargets := natBitEncoding
abbrev B_planeNumericPhaseTargets := boolBitEncoding
abbrev PlaneNumericPhaseTargets.NN := prodBitEncoding N_planeNumericPhaseTargets N_planeNumericPhaseTargets
open PlaneNumericPhaseTargets
abbrev PlaneNumericPhaseTargets.NB := prodBitEncoding N_planeNumericPhaseTargets B_planeNumericPhaseTargets
abbrev PlaneNumericPhaseTargets.LNN := listBitEncoding NN
abbrev PlaneNumericPhaseTargets.LNB := listBitEncoding NB
abbrev PlaneNumericPhaseTargets.Port := prodBitEncoding N_planeNumericPhaseTargets NN
abbrev PlaneNumericPhaseTargets.Context := prodBitEncoding N_planeNumericPhaseTargets LNN
abbrev LetterInput := prodBitEncoding Context NB

/-- Attach a fixed shore to the edge label of a physical port record. -/
noncomputable def numericRawDartOfPortProgram
    (side : Bool) : Program NumericPortRecord
      (ℕ × Bool) Port NB := by
  let edge : Program _ _ Port N_planeNumericPhaseTargets :=
    projectFirst N_planeNumericPhaseTargets NN
  let tag : Program _ _ Port B_planeNumericPhaseTargets :=
    constant Port B_planeNumericPhaseTargets side
  exact edge.fanout tag

/-- The dart of a port is its edge with the given side. -/
@[simp] theorem numericRawDartOfPortProgram_run
    (side : Bool) (record : NumericPortRecord) :
    (numericRawDartOfPortProgram side).run record =
      (record.1, side) := rfl


/-- The source-ordered numeric dart list on the two bipartite shores. -/
def numericRawOrderedDarts (code : NumericCode) :
    List (ℕ × Bool) :=
  (numericPortTable code.2.1).map
      (fun record => (record.1, false)) ++
    (numericPortTable code.2.2).map
      (fun record => (record.1, true))

/-- Standard polynomial-time TM2 for the source-ordered dart list. -/
noncomputable def numericRawOrderedDartsProgram :
    Program NumericCode (List (ℕ × Bool))
      numericCodeBitEncoding LNB := by
  let sideDarts (side : Bool) :
      Program NumericCode (List (ℕ × Bool))
        numericCodeBitEncoding LNB :=
    (mapFramedList (numericRawDartOfPortProgram side)).comp
      (numericPortTableProgram.comp
        (numericSideProgram side))
  exact (appendFramedList NB).comp
    ((sideDarts false).fanout (sideDarts true))

/-- `numericRawOrderedDartsProgram` computes `numericRawOrderedDarts`. -/
@[simp] theorem numericRawOrderedDartsProgram_run
    (code : NumericCode) :
    numericRawOrderedDartsProgram.run code =
      numericRawOrderedDarts code := by
  simp [numericRawOrderedDartsProgram,
    numericRawOrderedDarts, numericSideProgram,
    numericPortTableProgram_run]
  congr 1

/-- Annotate one source dart by its paired destination rank and the
boundary bit of a numbered face. A missing endpoint pair gives zeros,
making the function total on malformed numeric words. -/
def numericRawFaceLetter
    (face : ℕ) (edges : List (ℕ × ℕ))
    (dart : ℕ × Bool) : ℕ × Bool :=
  let endpoints := edges[dart.1]?.getD (0, 0)
  (2 * dart.1 + if dart.2 then 0 else 1,
    numericIncidenceBit face endpoints)

/-- Standard polynomial-time TM2 for one face-annotated numeric dart. -/
noncomputable def numericRawFaceLetterProgram :
    Program ((ℕ × List (ℕ × ℕ)) ×
      (ℕ × Bool)) (ℕ × Bool)
      LetterInput NB := by
  let context : Program _ _ LetterInput Context :=
    projectFirst Context NB
  let dart : Program _ _ LetterInput NB :=
    projectSecond Context NB
  let face : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    (projectFirst N_planeNumericPhaseTargets LNN).comp context
  let edges : Program _ _ LetterInput LNN :=
    (projectSecond N_planeNumericPhaseTargets LNN).comp context
  let edge : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    (projectFirst N_planeNumericPhaseTargets B_planeNumericPhaseTargets).comp dart
  let side : Program _ _ LetterInput B_planeNumericPhaseTargets :=
    (projectSecond N_planeNumericPhaseTargets B_planeNumericPhaseTargets).comp dart
  let endpointsProgram : Program _ _ LetterInput NN :=
    (selectFramedListGetD NN (0, 0)).comp
      (edge.fanout edges)
  let source : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    (projectFirst N_planeNumericPhaseTargets N_planeNumericPhaseTargets).comp endpointsProgram
  let target : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    (projectSecond N_planeNumericPhaseTargets N_planeNumericPhaseTargets).comp endpointsProgram
  let bitXor : Program (Bool × Bool) Bool
      (prodBitEncoding B_planeNumericPhaseTargets B_planeNumericPhaseTargets) B_planeNumericPhaseTargets :=
    ofFiniteDomain (prodBitEncoding B_planeNumericPhaseTargets B_planeNumericPhaseTargets) B_planeNumericPhaseTargets
      (fun bits => bits.1 ^^ bits.2)
  let bit : Program _ _ LetterInput B_planeNumericPhaseTargets :=
    bitXor.comp
      ((equal.comp (source.fanout face)).fanout
        (equal.comp (target.fanout face)))
  let doubled : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    add.comp (edge.fanout edge)
  let offset : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    (ofFiniteDomain B_planeNumericPhaseTargets N_planeNumericPhaseTargets
      (fun shore => if shore then 0 else 1)).comp side
  let rank : Program _ _ LetterInput N_planeNumericPhaseTargets :=
    add.comp (doubled.fanout offset)
  exact (rank.fanout bit).transport
    (fun input => numericRawFaceLetter
      input.1.1 input.1.2 input.2)
    (by
      rintro ⟨⟨faceNumber, endpoints⟩, ⟨edgeNumber, shore⟩⟩
      simp [numericRawFaceLetter,
        numericIncidenceBit, context, dart,
        face, edges, edge, side, endpointsProgram,
        source, target, bitXor, bit,
        doubled, offset, rank, Nat.two_mul,
        selectFramedListGetD_run])

/-- `numericRawFaceLetterProgram` computes `numericRawFaceLetter`. -/
@[simp] theorem numericRawFaceLetterProgram_run
    (face : ℕ) (edges : List (ℕ × ℕ))
    (dart : ℕ × Bool) :
    numericRawFaceLetterProgram.run
        ((face, edges), dart) =
      numericRawFaceLetter face edges dart := rfl

/-- A dense target bit from an endpoint table and a source-ordered
numeric dart list. -/
def numericRawFacePhaseTarget
    (edges : List (ℕ × ℕ))
    (darts : List (ℕ × Bool))
    (face : ℕ) : Bool :=
  numericOddInversionPhase
    (darts.map (numericRawFaceLetter face edges))

/-- Standard polynomial-time TM2 for one numeric face target. -/
noncomputable def numericRawFacePhaseTargetProgram :
    Program ((List (ℕ × ℕ) ×
      List (ℕ × Bool)) ×
      (ℕ × ℕ)) Bool
      (prodBitEncoding
        (prodBitEncoding LNN LNB) NN) B_planeNumericPhaseTargets := by
  let input := prodBitEncoding
    (prodBitEncoding LNN LNB) NN
  let tables : Program _ _ input
      (prodBitEncoding LNN LNB) :=
    projectFirst (prodBitEncoding LNN LNB) NN
  let indexed : Program _ _ input NN :=
    projectSecond (prodBitEncoding LNN LNB) NN
  let edges : Program _ _ input LNN :=
    (projectFirst LNN LNB).comp tables
  let darts : Program _ _ input LNB :=
    (projectSecond LNN LNB).comp tables
  let face : Program _ _ input N_planeNumericPhaseTargets :=
    (projectFirst N_planeNumericPhaseTargets N_planeNumericPhaseTargets).comp indexed
  let context : Program _ _ input Context :=
    face.fanout edges
  let letters : Program _ _ input LNB :=
    (retainedWordRow numericRawFaceLetterProgram).comp
      (context.fanout darts)
  exact numericOddInversionPhaseProgram.comp letters

/-- The face phase target program computes the phase target of a face. -/
@[simp] theorem numericRawFacePhaseTargetProgram_run
    (edges : List (ℕ × ℕ))
    (darts : List (ℕ × Bool))
    (face value : ℕ) :
    numericRawFacePhaseTargetProgram.run
        ((edges, darts), (face, value)) =
      numericRawFacePhaseTarget edges darts face := by
  simp [numericRawFacePhaseTargetProgram,
    numericRawFacePhaseTarget]

/-- One target bit for each numbered dart of the computed map table.
Every numeric face ID is a dart ID, so this dense table covers all
actual faces while assigning harmless bits to unused IDs. -/
noncomputable def numericRawFacePhaseTargets
    (code : NumericCode) : List Bool :=
  (numericRawRotationTable code).mapIdx fun face _ =>
    numericRawFacePhaseTarget
      (numericRawFaceEndpointPairs code)
      (numericRawOrderedDarts code) face

/-- Standard polynomial-time TM2 from proof-free numeric codes to the
dense Koszul phase target table. -/
noncomputable def numericRawFacePhaseTargetsProgram :
    Program NumericCode (List Bool)
      numericCodeBitEncoding (listBitEncoding B_planeNumericPhaseTargets) := by
  let edges := numericRawFaceEndpointPairsProgram
  let darts := numericRawOrderedDartsProgram
  let indexed : Program NumericCode
      (List (ℕ × ℕ)) numericCodeBitEncoding LNN :=
    (enumerateFramedList N_planeNumericPhaseTargets).comp
      numericRawRotationTableProgram
  exact (retainedWordRow
    numericRawFacePhaseTargetProgram).comp
      ((edges.fanout darts).fanout indexed)

/-- `numericRawFacePhaseTargetsProgram` computes `numericRawFacePhaseTargets`. -/
@[simp] theorem numericRawFacePhaseTargetsProgram_run
    (code : NumericCode) :
    numericRawFacePhaseTargetsProgram.run code =
      numericRawFacePhaseTargets code := by
  simp [numericRawFacePhaseTargetsProgram,
    numericRawFacePhaseTargets,
    List.mapIdx_eq_ofFn]
  funext i
  simp [Function.comp_apply,
    numericRawFacePhaseTargetProgram_run]

/-- The polynomial-time program sending `code` to `numericRawFacePhaseTargets code.toNumeric`. -/
noncomputable def rawCodeFacePhaseTargetsProgram :
    Program RawCode (List Bool)
      rawCodeBitEncoding (listBitEncoding B_planeNumericPhaseTargets) where
  run code := numericRawFacePhaseTargetsProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericRawFacePhaseTargetsProgram.run)
      (function := fun code : RawCode =>
        numericRawFacePhaseTargetsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericRawFacePhaseTargetsProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericRawFacePhaseTargetsProgram.run)
      (function := fun code : RawCode =>
        numericRawFacePhaseTargetsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericRawFacePhaseTargetsProgram.polytime

/-- The face phase targets program computes the phase targets of all faces. -/
@[simp] theorem rawCodeFacePhaseTargetsProgram_run
    (code : RawCode) :
    rawCodeFacePhaseTargetsProgram.run code =
      numericRawFacePhaseTargets code.toNumeric :=
  numericRawFacePhaseTargetsProgram_run code.toNumeric

end SymPlGH.Bridge
