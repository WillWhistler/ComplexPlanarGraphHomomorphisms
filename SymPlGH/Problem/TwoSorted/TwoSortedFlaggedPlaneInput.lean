module

public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Paid per-edge flags on a two-sorted plane input

The public graph retains every edge occurrence. The additional Boolean
row is aligned with its edge list, and the length proof is erased.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

abbrev TwoSortedFlaggedPlaneInput.EdgeBits := prodBitEncoding natBitEncoding natBitEncoding
open TwoSortedFlaggedPlaneInput
abbrev TwoSortedFlaggedPlaneInput.FlagBits := listBitEncoding boolBitEncoding
abbrev TwoSortedFlaggedPlaneInput.PairBits := prodBitEncoding publicInputBits FlagBits

/-- A plane graph with one physical Boolean flag in each original edge slot.
The length certificate has no encoded payload. -/
abbrev FlaggedPlaneInput :=
  {record : PlaneInput × List Bool //
    record.2.length = record.1.val.edges.length}

/-- Framed graph and flag words, with the length proof erased. -/
def flaggedPlaneInputBits : BitEncoding FlaggedPlaneInput :=
  BitEncoding.restrict PairBits
    (fun record : PlaneInput × List Bool =>
      record.2.length = record.1.val.edges.length)

/-- The flag attached to an exact original edge occurrence. -/
def FlaggedPlaneInput.flag (input : FlaggedPlaneInput)
    (edge : Fin input.val.1.val.edges.length) : Bool :=
  input.val.2.get (Fin.cast input.property.symm edge)

/-- Paid projection of the original plane graph. -/
def flaggedGraphProgram :
    Program FlaggedPlaneInput PlaneInput flaggedPlaneInputBits publicInputBits :=
  (projectFirst publicInputBits FlagBits).restrictInput

/-- Running `flaggedGraphProgram` on `input` returns `input.val.1`. -/
@[simp] theorem flaggedGraphProgram_run (input : FlaggedPlaneInput) :
    flaggedGraphProgram.run input = input.val.1 := rfl

/-- Paid projection of the one-flag-per-occurrence row. -/
def flaggedFlagsProgram :
    Program FlaggedPlaneInput (List Bool) flaggedPlaneInputBits FlagBits :=
  (projectSecond publicInputBits FlagBits).restrictInput

/-- The flags program returns the flags of a flagged input. -/
@[simp] theorem flaggedFlagsProgram_run (input : FlaggedPlaneInput) :
    flaggedFlagsProgram.run input = input.val.2 := rfl

/-- Source-paid extraction of the ordered numeric edge list. -/
def GraphCode.edgeRowsProgram :
    Program GraphCode (List (ℕ × ℕ)) graphNumericEncoding
      (listBitEncoding EdgeBits) :=
  Program.ofPolytime _ _ GraphCode.edges (by
    let U := unaryNatBitEncoding
    let L := listBitEncoding EdgeBits
    let edges := (projectSecond U L).comp
      (projectSecond U (prodBitEncoding U L))
    apply PolytimeComputable.transport_encoding
      (inputMap := fun g : GraphCode =>
        (g.leftVertices, (g.rightVertices, g.edges)))
      (function := GraphCode.edges)
      (raw := edges.polytime)
    · intro _
      rfl
    · intro _
      rfl)

/-- The edge rows program reads the edges of the graph code. -/
@[simp] theorem GraphCode.edgeRowsProgram_run (g : GraphCode) :
    GraphCode.edgeRowsProgram.run g = g.edges := rfl

/-- The old edge row pays for a false flag at every occurrence. -/
def falseFlagRowProgram :
    Program PlaneInput (List Bool) publicInputBits FlagBits :=
  (mapFramedList (constant EdgeBits boolBitEncoding false)).comp
    (GraphCode.edgeRowsProgram.comp PlaneInput.publicToNumericProgram)

/-- Running `falseFlagRowProgram` on `input` returns `List.replicate input.val.edges.length false`. -/
@[simp] theorem falseFlagRowProgram_run (input : PlaneInput) :
    falseFlagRowProgram.run input =
      List.replicate input.val.edges.length false := by
  change input.val.edges.map (fun _ => false) = _
  simp

/-- Costed constant-false lift into the length-certified flagged input.
The source's graph bits are retained and only the paid flag row is added. -/
def plainToFlaggedProgram :
    Program PlaneInput FlaggedPlaneInput
      publicInputBits flaggedPlaneInputBits := by
  let pair := (Program.identity publicInputBits).fanout falseFlagRowProgram
  exact pair.certifyOutput (by
    intro input
    change (falseFlagRowProgram.run input).length =
      input.val.edges.length
    rw [falseFlagRowProgram_run]
    simp)

/-- Flagging keeps the graph. -/
@[simp] theorem plainToFlaggedProgram_graph (input : PlaneInput) :
    (plainToFlaggedProgram.run input).val.1 = input := rfl

/-- Flagging sets every flag to false. -/
@[simp] theorem plainToFlaggedProgram_flag (input : PlaneInput)
    (edge : Fin input.val.edges.length) :
    (plainToFlaggedProgram.run input).flag
      (Fin.cast (by simp [plainToFlaggedProgram]) edge) = false := by
  simp [FlaggedPlaneInput.flag, plainToFlaggedProgram]

/-- The signed source value reads the Boolean row at the exact edge index. -/
def FlaggedPlaneInput.signedValue {L R : Type}
    [Fintype L] [Fintype R]
    (input : FlaggedPlaneInput) (A : L → R → ℂ) : ℂ :=
  signedEdgeValue input.val.1.val
    (Classical.choose input.val.1.property) input.flag A

end
end SymPlGH.TwoSorted
