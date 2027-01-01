module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSingleton
public import SymPlGH.Problem.Public.PublicLaplacianRowsWriter
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Paid singleton-label word for the mixed-arity Boolean Holant source

The public graph's vertex header is unary. One source-paid scan emits
one zero roster label per vertex, including isolates, and retains the
original graph word. The labelled source certificate is added only after
restricting to the regular singleton input.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge

abbrev U_binaryMixedHolantSingletonProgram := SymPlGH.unaryNatBitEncoding
abbrev N_binaryMixedHolantSingletonProgram := SymPlGH.natBitEncoding
private abbrev Edges := SymPlGH.listBitEncoding
  (SymPlGH.prodBitEncoding N_binaryMixedHolantSingletonProgram N_binaryMixedHolantSingletonProgram)
private abbrev GraphRecord := SymPlGH.prodBitEncoding U_binaryMixedHolantSingletonProgram Edges
abbrev BinaryMixedHolantSingletonProgram.Labels := SymPlGH.listBitEncoding N_binaryMixedHolantSingletonProgram
open BinaryMixedHolantSingletonProgram

/-- The public graph word has a paid unary vertex-count readout. -/
theorem binaryMixedHolantPublicVertexUnary_polytime :
    PolytimeComputable ghBits U_binaryMixedHolantSingletonProgram
      (fun input : PlaneGraphInput => input.val.vertices) := by
  let count : Program (ℕ × List (ℕ × ℕ)) ℕ GraphRecord U_binaryMixedHolantSingletonProgram :=
    projectFirst U_binaryMixedHolantSingletonProgram Edges
  have hraw := TM2OutputSize.comp_polytime_witnesses
    publicGraph_to_numericTuple count.polytime
  obtain ⟨machine⟩ := hraw
  have hplane : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput U_binaryMixedHolantSingletonProgram.encode
      (fun input : PlaneGraphInput => input.val.vertices)) := by
    refine ⟨{machine with outputsFun := ?_}⟩
    intro input
    simpa [encodePlaneGraphInput, count] using machine.outputsFun input.val
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      ghBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have h := TM2OutputSize.comp_polytime_witnesses hunbit hplane
  change Nonempty (Turing.TM2ComputableInPolyTime
    ghBits.encode U_binaryMixedHolantSingletonProgram.encode
    (fun input : PlaneGraphInput => input.val.vertices))
  simpa [Function.comp_def] using h

/-- One literal zero label per unary header marker. -/
noncomputable def binaryMixedHolantZeroLabelsProgram :
    Program PlaneGraphInput (List ℕ) ghBits Labels := by
  let count : Program PlaneGraphInput ℕ ghBits U_binaryMixedHolantSingletonProgram :=
    Program.ofPolytime ghBits U_binaryMixedHolantSingletonProgram
      (fun input => input.val.vertices)
      binaryMixedHolantPublicVertexUnary_polytime
  let zero : Program Unit ℕ SymPlGH.unitBitEncoding N_binaryMixedHolantSingletonProgram :=
    constant SymPlGH.unitBitEncoding N_binaryMixedHolantSingletonProgram 0
  exact (mapFramedList zero).comp (unaryMarkers.comp count)

/-- The zero labels program returns the label `0` for every vertex. -/
@[simp] theorem binaryMixedHolantZeroLabelsProgram_run
    (input : PlaneGraphInput) :
    binaryMixedHolantZeroLabelsProgram.run input =
      List.replicate input.val.vertices 0 := by
  simp [binaryMixedHolantZeroLabelsProgram, unaryMarkers,
    List.map_replicate]

/-- The complete paid underlying word: unchanged public graph, then
one zero numeric label per vertex. -/
noncomputable def binaryMixedHolantSingletonRawProgram :
    Program PlaneGraphInput BinaryMixedHolantRaw
      ghBits binaryMixedHolantRawBits :=
  (Program.identity ghBits).fanout binaryMixedHolantZeroLabelsProgram

/-- Running `binaryMixedHolantSingletonRawProgram` on `input` returns `(input, List.replicate
    input.val.vertices 0)`. -/
@[simp] theorem binaryMixedHolantSingletonRawProgram_run
    (input : PlaneGraphInput) :
    binaryMixedHolantSingletonRawProgram.run input =
      (input, List.replicate input.val.vertices 0) := by
  simp [binaryMixedHolantSingletonRawProgram]

/-- A regular singleton public word is printed as a certified one-label
mixed Holant word by the same source-paid machine. -/
noncomputable def binaryMixedHolantSingletonProgram
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2) :
    Program (RegularPlaneGraphInput f.arity)
      (BinaryMixedHolantInput E [f])
      (ghBits.restrict (PublicRegular f.arity))
      (binaryMixedHolantBits E [f]) := by
  let raw := binaryMixedHolantSingletonRawProgram.restrictInput
    (predicate := PublicRegular f.arity)
  apply raw.certifyOutput
  intro input
  change BinaryMixedHolantValid E [f]
    (binaryMixedHolantSingletonRawProgram.run input.val)
  simpa only [binaryMixedHolantSingletonRawProgram_run,
    binaryMixedHolantSingleton_raw] using
    (binaryMixedHolantSingleton E f input).property

/-- The singleton program computes the mixed Holant value for a single signature. -/
@[simp] theorem binaryMixedHolantSingletonProgram_run
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    (binaryMixedHolantSingletonProgram E f).run input =
      binaryMixedHolantSingleton E f input := by
  apply Subtype.ext
  change binaryMixedHolantSingletonRawProgram.run input.val =
    (binaryMixedHolantSingleton E f input).val
  simp

/-- The regular-source bits and the singleton program's input
bits are the same public word. -/
theorem binaryMixedHolantSingletonProgram_inputBits
    (n : ℕ) :
    ghBits.restrict (PublicRegular n) =
      regularPublicBits n := by
  rfl

/-- The paid singleton embedding preserves the exact contraction value,
with no postprocessing or scalar factor. -/
theorem binaryMixedHolantSingletonProgram_value
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    binaryMixedHolantValue E [f]
      ((binaryMixedHolantSingletonProgram E f).run input) =
        regularBinarySignatureValue E f input := by
  rw [binaryMixedHolantSingletonProgram_run,
    binaryMixedHolantSingleton_value]

end SymPlGH.GHStatement
