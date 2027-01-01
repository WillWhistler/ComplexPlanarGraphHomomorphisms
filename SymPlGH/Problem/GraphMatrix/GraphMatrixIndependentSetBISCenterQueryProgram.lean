module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenters
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Costed single-query writer for degree-two bipartite centers

The source is a checked binary-constraint graph and a physically unary
copy count. The writer emits the checked bipartite graph with original
vertices on the left and edge-major right centers. Its raw client is
total on short scopes and zero copy counts; checked input supplies the
exact two-port alignment theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixIndependentSetBISCenterQueryProgram := natBitEncoding
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.U := unaryNatBitEncoding
open GraphMatrixIndependentSetBISCenterQueryProgram
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.NN := prodBitEncoding N_graphMatrixIndependentSetBISCenterQueryProgram N_graphMatrixIndependentSetBISCenterQueryProgram
abbrev EdgeList := listBitEncoding NN
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.RawFields := prodBitEncoding U CList
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixIndependentSetBISCenterQueryProgram.RawInput := prodBitEncoding RawSource U
abbrev CenterMetadata := prodBitEncoding CList U
abbrev CenterInput := prodBitEncoding CenterMetadata N_graphMatrixIndependentSetBISCenterQueryProgram

def defaultConstraint : RawConstraint :=
  { label := 0, scope := [0, 0] }

/-- The total numeric two-incidence row for one right-center index. -/
def rawIndependentSetCenterIncidences
    (constraints : List RawConstraint) (k center : ℕ) :
    List (ℕ × ℕ) :=
  let edge := constraints[center / k]?.getD defaultConstraint
  [(edge.scope[0]?.getD 0, center),
   (edge.scope[1]?.getD 0, center)]

/-- Select the source edge at `center / k` and print its two endpoint
incidences. The divisor-zero behavior is total but is never used by a
generated center when `k=0`. -/
noncomputable def rawIndependentSetCenterIncidencesProgram :
    Program ((List RawConstraint × ℕ) × ℕ)
      (List (ℕ × ℕ)) CenterInput EdgeList := by
  let metadata := projectFirst CenterMetadata N_graphMatrixIndependentSetBISCenterQueryProgram
  let center := projectSecond CenterMetadata N_graphMatrixIndependentSetBISCenterQueryProgram
  let constraints := (projectFirst CList U).comp metadata
  let k := (projectSecond CList U).comp metadata
  let quotient := (projectFirst N_graphMatrixIndependentSetBISCenterQueryProgram N_graphMatrixIndependentSetBISCenterQueryProgram).comp
    (naturalDivMod.comp (center.fanout (unaryToBinary.comp k)))
  let edge := (selectFramedListGetD C defaultConstraint).comp
    (quotient.fanout constraints)
  let first := (rawEndpointProgram 0).comp edge
  let second := (rawEndpointProgram 1).comp edge
  exact (listFixedPrograms CenterInput NN
    [first.fanout center, second.fanout center]).transport
      (fun input => rawIndependentSetCenterIncidences
        input.1.1 input.1.2 input.2)
      (by
        rintro ⟨⟨rawEdges, copyCount⟩, position⟩
        simp [rawIndependentSetCenterIncidences, first,
          second, edge, quotient, constraints, k, center,
          metadata])

/-- The program lists the incidences of the edge centres with their endpoints. -/
@[simp] theorem rawIndependentSetCenterIncidencesProgram_run
    (constraints : List RawConstraint) (k center : ℕ) :
    rawIndependentSetCenterIncidencesProgram.run
      ((constraints, k), center) =
      rawIndependentSetCenterIncidences constraints k center := rfl

/-- The raw edge occurrence list, in center order. -/
def rawIndependentSetCenterEdges
    (constraints : List RawConstraint) (k : ℕ) :
    List (ℕ × ℕ) :=
  ((List.range (constraints.length * k)).map fun center =>
    rawIndependentSetCenterIncidences constraints k center).flatten

/-- Print every physical center and flatten its two incidences. -/
noncomputable def rawIndependentSetCenterEdgesProgram :
    Program (List RawConstraint × ℕ) (List (ℕ × ℕ))
      CenterMetadata EdgeList := by
  let constraints := projectFirst CList U
  let k := projectSecond CList U
  let count := mulUnary.comp
    ((framedListLengthUnary C).comp constraints |>.fanout k)
  let centers := unaryRange.comp count
  let rows := (retainedWordRow
    rawIndependentSetCenterIncidencesProgram).comp
      ((Program.identity CenterMetadata).fanout centers)
  exact (flattenFramedList NN).comp rows |>.transport
    (fun input => rawIndependentSetCenterEdges input.1 input.2)
    (by
      rintro ⟨rawEdges, copyCount⟩
      simp [rawIndependentSetCenterEdges, rows, centers,
        count, constraints, k])

/-- `rawIndependentSetCenterEdgesProgram` computes `rawIndependentSetCenterEdges`. -/
@[simp] theorem rawIndependentSetCenterEdgesProgram_run
    (constraints : List RawConstraint) (k : ℕ) :
    rawIndependentSetCenterEdgesProgram.run (constraints, k) =
      rawIndependentSetCenterEdges constraints k := rfl

/-- Expose a raw CSP instance's unary vertex count and framed
constraint row as one physical pair. -/
noncomputable def rawIndependentSetSourceFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields := by
  have hpoly : PolytimeComputable RawSource RawFields
      RawInstance.serialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := RawInstance.serialise)
      (raw := (Program.identity RawFields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The program returns the variable count and the constraints of the raw source. -/
@[simp] theorem rawIndependentSetSourceFieldsProgram_run
    (raw : RawInstance) :
    rawIndependentSetSourceFieldsProgram.run raw =
      (raw.variableCount, raw.constraints) := rfl

/-- Raw bipartite query printer. Its output is exactly the physical
triple stored beneath the checked target code. -/
noncomputable def rawIndependentSetBISCenterQueryProgram :
    Program (RawInstance × ℕ) BipartiteIndependentSet.RawCode
      RawInput BipartiteIndependentSet.rawBitEncoding := by
  let raw := projectFirst RawSource U
  let k := projectSecond RawSource U
  let fields := rawIndependentSetSourceFieldsProgram.comp raw
  let left := (projectFirst U CList).comp fields
  let constraints := (projectSecond U CList).comp fields
  let right := mulUnary.comp
    (((framedListLengthUnary C).comp constraints).fanout k)
  let edges := rawIndependentSetCenterEdgesProgram.comp
    (constraints.fanout k)
  exact left.fanout (right.fanout edges)

/-- The program builds the bipartite independent set query with the source vertices on the left and
    the edge centres on the right. -/
@[simp] theorem rawIndependentSetBISCenterQueryProgram_run
    (raw : RawInstance) (k : ℕ) :
    rawIndependentSetBISCenterQueryProgram.run (raw, k) =
      (raw.variableCount,
        (raw.constraints.length * k,
          rawIndependentSetCenterEdges raw.constraints k)) := by
  simp [rawIndependentSetBISCenterQueryProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawIndependentSetCenterIncidences_eq_typed
    (source : Code) (k : ℕ)
    (center : Fin ((edgesOfCode source).length * k)) :
    rawIndependentSetCenterIncidences source.val.constraints k center.val =
      let edge := independentSetCenterEdge source k center
      [(edge.1.val, center.val), (edge.2.val, center.val)] := by
  let edgeIndex := (finProdFinEquiv.symm center).1
  have hdiv : edgeIndex.val = center.val / k := by
    rfl
  have hindex : center.val / k < (edgesOfCode source).length := by
    simpa [← hdiv] using edgeIndex.isLt
  have hselected :
      source.val.constraints[center.val / k]?.getD defaultConstraint =
        { label := 0,
          scope := [
            (independentSetCenterEdge source k center).1.val,
            (independentSetCenterEdge source k center).2.val] } := by
    rw [source_constraints_eq_edge_rows]
    rw [List.getElem?_eq_getElem (by simpa using hindex)]
    simp [independentSetCenterEdge, independentSetEdgeAt,
      List.getElem_map]
  simp [rawIndependentSetCenterIncidences, hselected]

private theorem rawIndependentSetCenterEdges_eq_typed
    (source : Code) (k : ℕ) :
    rawIndependentSetCenterEdges source.val.constraints k =
      (independentSetCenterIncidences source k).map
        (fun edge => (edge.1.val, edge.2.val)) := by
  unfold rawIndependentSetCenterEdges
    independentSetCenterIncidences
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_flatMap, List.map_map]
  rw [← edgesOfCode_length source]
  congr 1
  apply List.map_congr_left
  intro center _
  simp only [Function.comp_apply]
  rw [rawIndependentSetCenterIncidences_eq_typed]
  rfl

/-- The raw physical output agrees exactly with the checked semantic
query's erased bipartite graph word. -/
theorem rawIndependentSetBISCenterQueryProgram_eq_semantic
    (source : Code) (k : ℕ) :
    rawIndependentSetBISCenterQueryProgram.run (source.val, k) =
      (independentSetBISCenterQuery source k).val := by
  rw [rawIndependentSetBISCenterQueryProgram_run]
  change
    (source.val.variableCount,
      (source.val.constraints.length * k,
        rawIndependentSetCenterEdges source.val.constraints k)) =
    (source.val.variableCount,
      ((edgesOfCode source).length * k,
        (independentSetCenterIncidences source k).map
          (fun edge => (edge.1.val, edge.2.val))))
  simp [rawIndependentSetCenterEdges_eq_typed]

/-- A single source-paid checked bipartite query. The checked graph
certificate is erased from the printed word; the raw standard-TM2
printer supplies exactly its bytes. -/
noncomputable def independentSetBISCenterQueryProgram :
    Program (Code × ℕ) BipartiteIndependentSet.Code
      (prodBitEncoding bitEncoding U)
      BipartiteIndependentSet.bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding U)
      BipartiteIndependentSet.bitEncoding
      (fun input : Code × ℕ =>
        independentSetBISCenterQuery input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × ℕ => (input.1.val, input.2))
      (function := fun input : Code × ℕ =>
        independentSetBISCenterQuery input.1 input.2)
      (raw := rawIndependentSetBISCenterQueryProgram.polytime)
    · intro _
      rfl
    · rintro ⟨source, k⟩
      rw [rawIndependentSetBISCenterQueryProgram_eq_semantic]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The center query program writes the query with `k` copies. -/
@[simp] theorem independentSetBISCenterQueryProgram_run
    (source : Code) (k : ℕ) :
    independentSetBISCenterQueryProgram.run (source, k) =
      independentSetBISCenterQuery source k := rfl

end SymPlGH.Problem.GraphMatrix
