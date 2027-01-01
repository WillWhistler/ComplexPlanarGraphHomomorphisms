module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerDynamicQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramSourceSamples

/-!
# Source-paid four-port power samples

The complete planar source itself pays the number of selected right
four-port rows. A bounded binary sample index is converted to a unary
physical chain, then the dynamic original-palette query substitutes
the same chain at every selected occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

noncomputable section


variable (P : Presentation 2)

/-- Read the marked right EQ₄ degree in unary from the actual public
right-row frames, including repeated incidences. -/
def caiFuVirtualRightEQFourDegreeProgram :
    Program (PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) ℕ
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))
      unaryNatBitEncoding := by
  let marked := equal.comp ((projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.right.length))
  exact (framedListLengthUnary flatRowEncoding).comp
    ((filterFramedList marked).comp
      (rawCodeRightFlatRowsProgram.comp
        (planeInputRawCodeProgram
          (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable]))))

/-- The virtual right quaternary equality degree program computes the degrees of the right
    equalities. -/
@[simp] theorem caiFuVirtualRightEQFourDegreeProgram_run
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    (caiFuVirtualRightEQFourDegreeProgram P).run input =
      caiFuFourMarkedDegree P input.val := by
  change ((filterFramedList (equal.comp
    ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (constant flatRowEncoding natBitEncoding P.palette.right.length)))).run
      (rawCodeRightFlatRowsProgram.run input.val)).length = _
  rw [rawCodeRightFlatRowsProgram_run, filterFramedList_run,
    List.filter_map, List.length_map]
  rfl

variable (caps : ActualEqualityCaps P.palette)
variable (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))

/-- The requested sample index is bounded by the unary source degree
before any physical copy markers are printed. -/
def caiFuFourPowerSampleQueryProgram :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × ℕ)
      (PlaneInput P)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        natBitEncoding)
      (planeInputBitEncoding P) := by
  let sourceBits := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let sourceInput := projectFirst sourceBits natBitEncoding
  let index := projectSecond sourceBits natBitEncoding
  let degree := (caiFuVirtualRightEQFourDegreeProgram P).comp sourceInput
  let markers := caiFuRightDiagonalMarkerProgram.comp (degree.fanout index)
  exact (caiFuFourDynamicPowerQueryProgram P caps source).comp
    (sourceInput.fanout markers)

/-- The `i`-th paid query installs the exact physical transfer power
at every temporary right EQ₄ occurrence. -/
theorem caiFuFourPowerSampleQueryProgram_value
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (i : Fin (caiFuFourMarkedDegree P input.val + 1)) :
    let actual := caiFuFourPowerBoundary caps source i.val
    planarHolantTarget P
      ((caiFuFourPowerSampleQueryProgram P caps source).run
        (input, i.val)) =
      planarHolantTarget
        (P.extend [] [caiFuFourTableSignature actual.sourceValue])
        (caiFuFourMarkedReweight P caiFuRightEQFourTable
          actual.sourceValue input) := by
  dsimp only
  simp only [caiFuFourPowerSampleQueryProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [caiFuVirtualRightEQFourDegreeProgram_run,
    caiFuRightDiagonalMarkerProgram_run (Nat.le_of_lt_succ i.isLt)]
  have value := caiFuFourDynamicPowerQueryProgram_value P caps source
    hsource hcap input (List.replicate i.val ())
  have hlen : (List.replicate i.val ()).length = i.val := by simp
  rw [hlen] at value
  exact value

end

end SymPlGH.Bridge
