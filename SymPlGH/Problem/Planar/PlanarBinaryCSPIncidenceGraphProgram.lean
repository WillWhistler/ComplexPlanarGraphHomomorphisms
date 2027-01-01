module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPIncidenceGraphCode
public import SymPlGH.Problem.Planar.PlanarBinaryCSPPublicNumericInput
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# A costed public binary CSP incidence writer

The unary variable count and the physical constraint frames pay for
the output vertex count. Indexed scans append one endpoint pair per
scope frame, with the original scope and constraint orders intact.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_planarBinaryCSPIncidenceGraphProgram := natBitEncoding
abbrev U_planarBinaryCSPIncidenceGraphProgram := unaryNatBitEncoding
abbrev PlanarBinaryCSPIncidenceGraphProgram.C := RawConstraint.bitEncoding
open PlanarBinaryCSPIncidenceGraphProgram
abbrev E_planarBinaryCSPIncidenceGraphProgram := prodBitEncoding N_planarBinaryCSPIncidenceGraphProgram N_planarBinaryCSPIncidenceGraphProgram
abbrev Row_planarBinaryCSPIncidenceGraphProgram := listBitEncoding E_planarBinaryCSPIncidenceGraphProgram

def incidenceScopeRowProgram :
    Program (ℕ × (ℕ × RawConstraint)) (List (ℕ × ℕ)) (prodBitEncoding N_planarBinaryCSPIncidenceGraphProgram (prodBitEncoding N_planarBinaryCSPIncidenceGraphProgram C)) Row_planarBinaryCSPIncidenceGraphProgram := by
  let count := projectFirst N_planarBinaryCSPIncidenceGraphProgram (prodBitEncoding N_planarBinaryCSPIncidenceGraphProgram C)
  let item := projectSecond N_planarBinaryCSPIncidenceGraphProgram (prodBitEncoding N_planarBinaryCSPIncidenceGraphProgram C)
  let index := (projectFirst N_planarBinaryCSPIncidenceGraphProgram C).comp item
  let endpoint := add.comp (count.fanout index)
  let scope := RawConstraint.scopeProgram.comp ((projectSecond N_planarBinaryCSPIncidenceGraphProgram C).comp item)
  exact (retainedWordRow (swapProduct N_planarBinaryCSPIncidenceGraphProgram N_planarBinaryCSPIncidenceGraphProgram)).comp (endpoint.fanout scope)

private theorem incidenceScopeRowProgram_run (count index : ℕ) (record : RawConstraint) :
    incidenceScopeRowProgram.run (count,(index,record)) = record.scope.map (fun v => (v,count + index)) := by
  simp only [incidenceScopeRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    add_run,RawConstraint.scopeProgram_run,retainedWordRow_run,swapProduct_run]

def incidenceGraphPayloadProgram :
    Program RawInstance (ℕ × List (ℕ × ℕ)) RawInstance.complexityBitEncoding (prodBitEncoding U_planarBinaryCSPIncidenceGraphProgram Row_planarBinaryCSPIncidenceGraphProgram) := by
  let variableCount := RawInstance.variableCountUnaryProgram
  let records := RawInstance.constraintsFrameProgram
  let count := addUnary.comp (variableCount.fanout ((framedListLengthUnary C).comp records))
  let rows := (indexedRetainedWordRow incidenceScopeRowProgram).comp ((unaryToBinary.comp variableCount).fanout records)
  exact count.fanout ((flattenFramedList E_planarBinaryCSPIncidenceGraphProgram).comp rows)

theorem incidenceGraphPayloadProgram_run (code : RawInstance) :
    incidenceGraphPayloadProgram.run code = (code.numericIncidenceGraphCode.vertices,code.numericIncidenceGraphCode.edges) := by
  simp only [incidenceGraphPayloadProgram,Program.fanout_run,Program.comp_run,RawInstance.variableCountUnaryProgram_run,
    RawInstance.constraintsFrameProgram_run,framedListLengthUnary_run,addUnary_run,flattenFramedList_run,
    indexedRetainedWordRow_run,unaryToBinary_run,incidenceScopeRowProgram_run,RawInstance.numericIncidenceGraphCode]

/-- Print the graph count and every scope slot at polynomial bit cost
on the raw numeric instance. -/
def RawInstance.numericIncidenceGraphProgram :
    Program RawInstance PlanarCounting.Statement.GraphCode RawInstance.complexityBitEncoding
      SymPlGH.TwoSorted.ordinaryGraphNumericEncoding :=
  Program.ofPolytime _ _ RawInstance.numericIncidenceGraphCode (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := incidenceGraphPayloadProgram.polytime)
    · intro code
      rfl
    · intro code
      rw [incidenceGraphPayloadProgram_run]
      rfl)

/-- Running `RawInstance.numericIncidenceGraphProgram` on `code` returns
    `code.numericIncidenceGraphCode`. -/
@[simp] theorem RawInstance.numericIncidenceGraphProgram_run (code : RawInstance) :
    RawInstance.numericIncidenceGraphProgram.run code = code.numericIncidenceGraphCode := rfl

end SymPlGH.Problem.CSP

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Parse the official input, then print the incidence graph in the
ordinary graph codec shared with the LR compiler adapters. -/
def publicPlaneInputIncidenceNumericProgram {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) GraphCode (bitizedEncoding (encodePlaneInput P) (encodePlaneInput_injective P))
      SymPlGH.TwoSorted.ordinaryGraphNumericEncoding :=
  SymPlGH.Problem.CSP.RawInstance.numericIncidenceGraphProgram.comp (publicPlaneInputToNumeric P)

/-- Running `publicPlaneInputIncidenceNumericProgram` on `input` returns
    `input.val.incidenceGraphCode`. -/
@[simp] theorem publicPlaneInputIncidenceNumericProgram_run {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (publicPlaneInputIncidenceNumericProgram P).run input = input.val.incidenceGraphCode := by
  simp [publicPlaneInputIncidenceNumericProgram,RawCode.toNumeric_incidenceGraphCode]

def incidenceGraphToPublicProgram :
    Program GraphCode GraphCode SymPlGH.TwoSorted.ordinaryGraphNumericEncoding publicGraphBits :=
  Program.ofPolytime _ _ id (by
    have recode := SymPlGH.TwoSorted.ordinaryNumeric_to_planarHom_polytime.comp
      planarHomGraph_to_publicBitized_polytime
    exact recode.congr (fun g => GraphCode.of_toPlanarHomCode g))

/-- The actual plane-graph word supplied to the public LR
adapter. Its validity and planarity proof are erased by the codec. -/
def publicPlaneInputIncidenceGraphProgram {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) PlaneGraphInput (bitizedEncoding (encodePlaneInput P) (encodePlaneInput_injective P))
      SymPlGH.GHStatement.publicInputBits.toFinEncoding := by
  let raw := incidenceGraphToPublicProgram.comp (publicPlaneInputIncidenceNumericProgram P)
  exact Program.ofPolytime _ _ PlaneInput.incidenceGraphInput (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      change publicGraphBits.encode ((publicPlaneInputIncidenceNumericProgram P).run input) =
        publicGraphBits.encode input.val.incidenceGraphCode
      rw [publicPlaneInputIncidenceNumericProgram_run])

/-- Running `publicPlaneInputIncidenceGraphProgram` on `input` returns `input.incidenceGraphInput`. -/
@[simp] theorem publicPlaneInputIncidenceGraphProgram_run {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (publicPlaneInputIncidenceGraphProgram P).run input = input.incidenceGraphInput := rfl

end BinaryPlanarCSP.Statement
