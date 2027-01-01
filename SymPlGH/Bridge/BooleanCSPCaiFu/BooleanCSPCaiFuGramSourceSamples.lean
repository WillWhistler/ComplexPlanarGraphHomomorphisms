module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramDynamicPowerQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightDiagonalSamples
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMarkedRightDiagonalSource

/-!
# Source-paid positive Gram-power sample queries

The public encoded source itself pays the number of temporary right
EQ₂ rows. Every sample index from zero through that count is converted
to a unary chain marker list and fed to the complete physical dynamic
right-boundary query machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform
open scoped Classical

noncomputable section

variable (P : Presentation 2)

/-- Extract the physical right row frames from the complete public
raw code; dependent edge-index certificates contribute no bytes. -/
def rawCodeRightFlatRowsProgram :
    Program RawCode (List FlatRow) rawCodeBitEncoding
      (listBitEncoding flatRowEncoding) where
  run code :=
    ((projectSecond (listBitEncoding flatRowEncoding)
      (listBitEncoding flatRowEncoding)).comp
      (projectSecond natBitEncoding flatSidesEncoding)).run
        (flattenCode code)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode =>
        ((projectSecond (listBitEncoding flatRowEncoding)
          (listBitEncoding flatRowEncoding)).comp
          (projectSecond natBitEncoding flatSidesEncoding)).run
            (flattenCode code))
      (raw := ((projectSecond (listBitEncoding flatRowEncoding)
        (listBitEncoding flatRowEncoding)).comp
        (projectSecond natBitEncoding flatSidesEncoding)).outputSize)
    · exact flattenCode_encode_eq
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode =>
        ((projectSecond (listBitEncoding flatRowEncoding)
          (listBitEncoding flatRowEncoding)).comp
          (projectSecond natBitEncoding flatSidesEncoding)).run
            (flattenCode code))
      (raw := ((projectSecond (listBitEncoding flatRowEncoding)
        (listBitEncoding flatRowEncoding)).comp
        (projectSecond natBitEncoding flatSidesEncoding)).polytime)
    · exact flattenCode_encode_eq
    · intro _; rfl

/-- The flat rows program lists the right rows of a raw code. -/
@[simp] theorem rawCodeRightFlatRowsProgram_run (code : RawCode) :
    rawCodeRightFlatRowsProgram.run code = code.right.map flattenRow := rfl

/-- Count the physical appended EQ₂ rows in unary directly from the
encoded planar source; row labels and port order are unchanged. -/
def caiFuVirtualRightEqualityDegreeProgram :
    Program (PlaneInput (P.extend [] [caiFuRightEqualitySignature])) ℕ
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
      unaryNatBitEncoding := by
  let marked := equal.comp ((projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.right.length))
  exact (framedListLengthUnary flatRowEncoding).comp
    ((filterFramedList marked).comp
      (rawCodeRightFlatRowsProgram.comp
        (planeInputRawCodeProgram (P.extend [] [caiFuRightEqualitySignature]))))

/-- The virtual right equality degree program computes the degrees of the right equalities. -/
@[simp] theorem caiFuVirtualRightEqualityDegreeProgram_run
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (caiFuVirtualRightEqualityDegreeProgram P).run input =
      caiFuMarkedRightDiagonalDegree P.palette input.val := by
  change ((filterFramedList (equal.comp
    ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.right.length)))).run
      (rawCodeRightFlatRowsProgram.run input.val)).length = _
  rw [rawCodeRightFlatRowsProgram_run, filterFramedList_run,
    List.filter_map, List.length_map]
  rfl

variable (copy : CaiFuNamedLeftCopyTwo P.palette)
variable (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))

/-- The sample index is bounded by the paid source count before it
is converted from binary to a unary chain length. -/
def caiFuBinaryGramSampleQueryProgram :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × ℕ)
      (PlaneInput P)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        natBitEncoding)
      (planeInputBitEncoding P) := by
  let sourceBits := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let source := projectFirst sourceBits natBitEncoding
  let index := projectSecond sourceBits natBitEncoding
  let degree := (caiFuVirtualRightEqualityDegreeProgram P).comp source
  let markers := caiFuRightDiagonalMarkerProgram.comp (degree.fanout index)
  exact (caiFuBinaryGramDynamicPowerQueryProgram P copy right).comp
    (source.fanout markers)

/-- The `i`-th program output installs exactly power `G^(i+1)` at
every temporary EQ₂ row, even when the input has no such row. -/
theorem caiFuBinaryGramSampleQueryProgram_value
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)) :
    planarHolantTarget P
      ((caiFuBinaryGramSampleQueryProgram P copy right).run (input, i.val)) =
      planarHolantTarget
        (P.extend [] [caiFuGramMatrixSignature P
          ((caiFuBinaryLeftGramMatrix P binary) ^
            ((List.replicate i.val ()).length + 1))])
        (caiFuGramPowerReweight P binary (List.replicate i.val ()) input) := by
  simp only [caiFuBinaryGramSampleQueryProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [caiFuVirtualRightEqualityDegreeProgram_run,
    caiFuRightDiagonalMarkerProgram_run (Nat.le_of_lt_succ i.isLt)]
  simpa using caiFuBinaryGramDynamicPowerQueryProgram_value P copy right binary
    htable rightFree input (List.replicate i.val ())

def unaryCountSuccessor : Program ℕ ℕ
    unaryNatBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary unitBitEncoding).comp
    ((appendFramedList unitBitEncoding).comp
      (unaryMarkers.fanout
        (constant unaryNatBitEncoding (listBitEncoding unitBitEncoding) [()])))

@[simp] theorem unaryCountSuccessor_run (n : ℕ) :
    unaryCountSuccessor.run n = n + 1 := by
  simp [unaryCountSuccessor, unaryMarkers]

/-- One paid query word per original-field interpolation sample,
in exact increasing power order `G¹,…,G^(m+1)`. -/
def caiFuBinaryGramSampleQueriesProgram :
    Program (PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
      (List (PlaneInput P))
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
      (listBitEncoding (planeInputBitEncoding P)) := by
  let sourceBits := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let count := unaryCountSuccessor.comp
    (caiFuVirtualRightEqualityDegreeProgram P)
  let indices := unaryRange.comp count
  exact (retainedWordRow (caiFuBinaryGramSampleQueryProgram P copy right)).comp
    ((Program.identity sourceBits).fanout indices)

/-- The Gram sample queries program writes the sample queries. -/
theorem caiFuBinaryGramSampleQueriesProgram_run
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (caiFuBinaryGramSampleQueriesProgram P copy right).run input =
      (List.range (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)).map
        (fun i => (caiFuBinaryGramSampleQueryProgram P copy right).run (input,i)) := by
  simp [caiFuBinaryGramSampleQueriesProgram, unaryCountSuccessor_run,
    caiFuVirtualRightEqualityDegreeProgram_run, retainedWordRow_run,
    unaryRange_run]

end

end SymPlGH.Bridge
