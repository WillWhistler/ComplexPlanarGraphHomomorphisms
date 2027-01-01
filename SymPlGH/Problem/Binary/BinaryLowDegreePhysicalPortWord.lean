module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalScopeProgram
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Paid physical half-edge roster at a mixed vertex

The two-pass canonical scope is refined to physical half-edge IDs:
the source end of edge `e` has ID `e`, and its target end has ID
`edgeCount + e`. A loop therefore contributes two distinct IDs to
the same vertex row. This is the numeric local row needed to print
the partial matching and its successor table for the low-degree
component algorithm.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalPortWord := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalPortWord.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalPortWord N_binaryLowDegreePhysicalPortWord
open BinaryLowDegreePhysicalPortWord
abbrev BinaryLowDegreePhysicalPortWord.Edges := SymPlGH.listBitEncoding NN
abbrev Context_binaryLowDegreePhysicalPortWord := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalPortWord Edges
abbrev ContextPort := SymPlGH.prodBitEncoding Context_binaryLowDegreePhysicalPortWord N_binaryLowDegreePhysicalPortWord
abbrev BinaryLowDegreePhysicalPortWord.Ports := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalPortWord

/-- Canonical source-end IDs followed by target-end IDs offset by the
public edge count. Both physical ends of a loop appear separately. -/
def binaryMixedNumericPhysicalPorts
    (vertex : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  binaryMixedNumericEndScope true vertex edges ++
    (binaryMixedNumericEndScope false vertex edges).map
      (fun edge => edges.length + edge)

noncomputable def binaryMixedEdgeCountProgram :
    Program (ℕ × List (ℕ × ℕ)) ℕ Context_binaryLowDegreePhysicalPortWord N_binaryLowDegreePhysicalPortWord :=
  unaryToBinary.comp
    ((framedListLengthUnary NN).comp (projectSecond N_binaryLowDegreePhysicalPortWord Edges))

@[simp] theorem binaryMixedEdgeCountProgram_run
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    binaryMixedEdgeCountProgram.run (vertex, edges) = edges.length := by
  simp [binaryMixedEdgeCountProgram]

noncomputable def binaryMixedTargetEndIDProgram :
    Program ((ℕ × List (ℕ × ℕ)) × ℕ) ℕ
      ContextPort N_binaryLowDegreePhysicalPortWord := by
  let context : Program _ _ ContextPort Context_binaryLowDegreePhysicalPortWord :=
    projectFirst Context_binaryLowDegreePhysicalPortWord N_binaryLowDegreePhysicalPortWord
  let edge : Program _ _ ContextPort N_binaryLowDegreePhysicalPortWord :=
    projectSecond Context_binaryLowDegreePhysicalPortWord N_binaryLowDegreePhysicalPortWord
  exact add.comp
    ((binaryMixedEdgeCountProgram.comp context).fanout edge)

@[simp] theorem binaryMixedTargetEndIDProgram_run
    (vertex edge : ℕ) (edges : List (ℕ × ℕ)) :
    binaryMixedTargetEndIDProgram.run ((vertex, edges), edge) =
      edges.length + edge := by
  simp [binaryMixedTargetEndIDProgram]

/-- Source-paid half-edge port list at one numeric vertex. The
input retains the physical framed edge row across both passes. -/
noncomputable def binaryMixedNumericPhysicalPortsProgram :
    Program (ℕ × List (ℕ × ℕ)) (List ℕ)
      Context_binaryLowDegreePhysicalPortWord Ports := by
  let source := binaryMixedNumericEndScopeProgram true
  let target : Program _ _ Context_binaryLowDegreePhysicalPortWord Ports :=
    (retainedWordRow binaryMixedTargetEndIDProgram).comp
      ((Program.identity Context_binaryLowDegreePhysicalPortWord).fanout
        (binaryMixedNumericEndScopeProgram false))
  exact (appendFramedList N_binaryLowDegreePhysicalPortWord).comp (source.fanout target)

/-- Running `binaryMixedNumericPhysicalPortsProgram` on `(vertex, edges)` returns
    `binaryMixedNumericPhysicalPorts vertex edges`. -/
@[simp] theorem binaryMixedNumericPhysicalPortsProgram_run
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    binaryMixedNumericPhysicalPortsProgram.run (vertex, edges) =
      binaryMixedNumericPhysicalPorts vertex edges := by
  simp [binaryMixedNumericPhysicalPortsProgram,
    binaryMixedNumericPhysicalPorts]

end SymPlGH.GHStatement
