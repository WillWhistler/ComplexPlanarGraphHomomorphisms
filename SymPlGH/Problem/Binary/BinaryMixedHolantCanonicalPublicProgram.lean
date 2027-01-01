module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalCSPProgram
public import SymPlGH.Problem.Public.PublicLaplacianRowsWriter
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Public mixed-Holant graph to checked numeric CSP

The public plane graph word is parsed once into its unary/framed numeric
record. The vertex-label list stays literal. The canonical CSP writer
then emits one checked constraint per vertex and one variable per edge.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge

abbrev N_binaryMixedHolantCanonicalPublicProgram := SymPlGH.natBitEncoding
private abbrev U := SymPlGH.unaryNatBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalPublicProgram N_binaryMixedHolantCanonicalPublicProgram
private abbrev Edges := SymPlGH.listBitEncoding NN
private abbrev Numeric := SymPlGH.prodBitEncoding U Edges
abbrev Labels_binaryMixedHolantCanonicalPublicProgram := SymPlGH.listBitEncoding N_binaryMixedHolantCanonicalPublicProgram

theorem binaryMixedPublicGraphNumeric_polytime :
    PolytimeComputable ghBits SymPlGH.Medial.isingGraphNumericEncoding
      (fun input : PlaneGraphInput => input.val) := by
  obtain ⟨machine⟩ := publicGraph_to_numericTuple
  have hplane : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput SymPlGH.Medial.isingGraphNumericEncoding.encode
      (fun input : PlaneGraphInput => input.val)) := by
    refine ⟨{machine with outputsFun := ?_}⟩
    intro input
    simpa [encodePlaneGraphInput,
      SymPlGH.Medial.isingGraphNumericEncoding] using
      machine.outputsFun input.val
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      ghBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have h := TM2OutputSize.comp_polytime_witnesses hunbit hplane
  change PolytimeComputable ghBits
    SymPlGH.Medial.isingGraphNumericEncoding
    ((fun input : PlaneGraphInput => input.val) ∘ id) at h
  simpa only [Function.comp_id] using h

/-- Public single-sorted graph parser into the numeric code used by the
physical canonical scope scanner. -/
noncomputable def binaryMixedPublicGraphNumericProgram :
    Program PlaneGraphInput GraphCode ghBits
      SymPlGH.Medial.isingGraphNumericEncoding :=
  Program.ofPolytime ghBits SymPlGH.Medial.isingGraphNumericEncoding
    (fun input => input.val) binaryMixedPublicGraphNumeric_polytime

/-- The public graph numeric program returns the underlying numeric graph of the input. -/
@[simp] theorem binaryMixedPublicGraphNumericProgram_run
    (input : PlaneGraphInput) :
    binaryMixedPublicGraphNumericProgram.run input = input.val := rfl

/-- Source-paid printer from the public graph plus literal roster labels
to a total raw edge-variable CSP code. -/
noncomputable def binaryMixedHolantRawCSPProgram :
    Program BinaryMixedHolantRaw RawInstance binaryMixedHolantRawBits
      RawInstance.complexityBitEncoding := by
  let graph : Program BinaryMixedHolantRaw PlaneGraphInput
      binaryMixedHolantRawBits ghBits :=
    projectFirst ghBits Labels_binaryMixedHolantCanonicalPublicProgram
  let labels : Program BinaryMixedHolantRaw (List ℕ)
      binaryMixedHolantRawBits Labels_binaryMixedHolantCanonicalPublicProgram :=
    projectSecond ghBits Labels_binaryMixedHolantCanonicalPublicProgram
  exact binaryMixedNumericCSPCodeProgram.comp
    ((binaryMixedPublicGraphNumericProgram.comp graph).fanout labels)

/-- Running `binaryMixedHolantRawCSPProgram` on `raw` returns `binaryMixedNumericCSPCode raw.1.val
    raw.2`. -/
@[simp] theorem binaryMixedHolantRawCSPProgram_run
    (raw : BinaryMixedHolantRaw) :
    binaryMixedHolantRawCSPProgram.run raw =
      binaryMixedNumericCSPCode raw.1.val raw.2 := by
  simp [binaryMixedHolantRawCSPProgram]
  rfl

/-- Certified public input compiler into the fixed roster CSP language.
The input graph's plane proof and roster arity proof carry no bytes. -/
noncomputable def binaryMixedHolantCanonicalCSPProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    Program (BinaryMixedHolantInput E roster)
      (CheckedRawCSP (binaryMixedHolantLanguage E roster))
      (binaryMixedHolantBits E roster)
      (checkedRawCSPBitEncoding (binaryMixedHolantLanguage E roster)) := by
  let raw := binaryMixedHolantRawCSPProgram.restrictInput
    (predicate := BinaryMixedHolantValid E roster)
  apply raw.certifyOutput
  intro input
  change (binaryMixedHolantRawCSPProgram.run input.val).WellFormed
    (binaryMixedHolantLanguage E roster).toIndexedArityFamily
  rw [binaryMixedHolantRawCSPProgram_run,
    binaryMixedNumericCSPCode_eq_canonical]
  exact binaryMixedCanonicalCSPCode_wellFormed E roster input

/-- Running `binaryMixedHolantCanonicalCSPProgram` on `input` returns `⟨binaryMixedCanonicalCSPCode
    E roster input, binaryMixedCanonicalCSPCode_wellFormed E roster input⟩`. -/
@[simp] theorem binaryMixedHolantCanonicalCSPProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedHolantCanonicalCSPProgram E roster).run input =
      ⟨binaryMixedCanonicalCSPCode E roster input,
        binaryMixedCanonicalCSPCode_wellFormed E roster input⟩ := by
  apply Subtype.ext
  simp [binaryMixedHolantCanonicalCSPProgram,
    binaryMixedHolantRawCSPProgram_run,
    binaryMixedNumericCSPCode_eq_canonical]

end SymPlGH.GHStatement
