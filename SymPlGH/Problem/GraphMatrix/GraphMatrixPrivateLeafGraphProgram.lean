module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourChoiceGraphProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Costed private-leaf graph writer

The source's ordered edge row is copied first. The writer then prints
one edge for each leaf index in vertex-major, leaf-minor order. The
declared vertex count is paid in unary, as is the supplied leaf
multiplicity.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixPrivateLeafGraphProgram := natBitEncoding
abbrev GraphMatrixPrivateLeafGraphProgram.U := unaryNatBitEncoding
open GraphMatrixPrivateLeafGraphProgram
abbrev GraphMatrixPrivateLeafGraphProgram.Pair := prodBitEncoding N_graphMatrixPrivateLeafGraphProgram N_graphMatrixPrivateLeafGraphProgram
abbrev GraphMatrixPrivateLeafGraphProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixPrivateLeafGraphProgram.CList := listBitEncoding C
abbrev GraphMatrixPrivateLeafGraphProgram.Fields := prodBitEncoding U CList
abbrev LeafMetadata := prodBitEncoding U U
abbrev GraphMatrixPrivateLeafGraphProgram.LeafInput := prodBitEncoding LeafMetadata N_graphMatrixPrivateLeafGraphProgram

/-- The total numeric old-vertex and private-tip pair for a leaf index. -/
def rawPrivateLeafPair (n t index : ℕ) : ℕ × ℕ :=
  (index / t, n + index)

/-- Read an index and unary leaf multiplicity, then print the two
numeric endpoints. The division-by-zero branch is total; a zero-leaf
schedule never calls it. -/
noncomputable def rawPrivateLeafPairProgram :
    Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) LeafInput Pair := by
  let metadata := projectFirst LeafMetadata N_graphMatrixPrivateLeafGraphProgram
  let index := projectSecond LeafMetadata N_graphMatrixPrivateLeafGraphProgram
  let n := (projectFirst U U).comp metadata
  let t := (projectSecond U U).comp metadata
  let quotient := (projectFirst N_graphMatrixPrivateLeafGraphProgram N_graphMatrixPrivateLeafGraphProgram).comp
    (naturalDivMod.comp (index.fanout (unaryToBinary.comp t)))
  let tip := add.comp ((unaryToBinary.comp n).fanout index)
  exact (quotient.fanout tip).transport
    (fun input => rawPrivateLeafPair input.1.1 input.1.2 input.2)
    (by rintro ⟨⟨vertexCount, multiplicity⟩, position⟩
        simp [rawPrivateLeafPair, quotient, tip, n, t,
          index, metadata])

/-- `rawPrivateLeafPairProgram` computes `rawPrivateLeafPair`. -/
@[simp] theorem rawPrivateLeafPairProgram_run
    (n t index : ℕ) :
    rawPrivateLeafPairProgram.run ((n, t), index) =
      rawPrivateLeafPair n t index := rfl

/-- One label-zero private-leaf edge. -/
noncomputable def rawPrivateLeafConstraintProgram :
    Program ((ℕ × ℕ) × ℕ) RawConstraint LeafInput C :=
  rawEqualityEdgeProgram.comp rawPrivateLeafPairProgram

/-- Print all private leaves in increasing flattened leaf index. -/
noncomputable def rawPrivateLeafRowProgram :
    Program (ℕ × ℕ) (List RawConstraint) LeafMetadata CList := by
  let count := mulUnary
  let indices := unaryRange.comp count
  exact (retainedWordRow rawPrivateLeafConstraintProgram).comp
    ((Program.identity LeafMetadata).fanout indices)

def rawLeafConstraint (n t index : ℕ) : RawConstraint :=
  { label := 0, scope := [index / t, n + index] }

/-- The row program lists the leaf constraints of the `n * t` leaves. -/
@[simp] theorem rawPrivateLeafRowProgram_run (n t : ℕ) :
    rawPrivateLeafRowProgram.run (n, t) =
      (List.range (n * t)).map (rawLeafConstraint n t) := by
  simp [rawPrivateLeafRowProgram,
    rawPrivateLeafConstraintProgram,
    rawLeafConstraint, rawPrivateLeafPair]

/-- Copy the old edge row and append the private-leaf block. -/
noncomputable def rawPrivateLeafFieldsProgram :
    Program ((ℕ × List RawConstraint) × ℕ)
      (ℕ × List RawConstraint)
      (prodBitEncoding Fields U) Fields := by
  let fields := projectFirst Fields U
  let t := projectSecond Fields U
  let n := (projectFirst U CList).comp fields
  let old := (projectSecond U CList).comp fields
  let metadata := n.fanout t
  let leaves := rawPrivateLeafRowProgram.comp metadata
  let count := addUnary.comp (n.fanout (mulUnary.comp metadata))
  let edges := (appendFramedList C).comp (old.fanout leaves)
  exact count.fanout edges

/-- The fields program adds `t` private leaves to each vertex. -/
@[simp] theorem rawPrivateLeafFieldsProgram_run
    (n t : ℕ) (constraints : List RawConstraint) :
    rawPrivateLeafFieldsProgram.run ((n, constraints), t) =
      (n + n * t,
        constraints ++
          (List.range (n * t)).map (rawLeafConstraint n t)) := by
  simp [rawPrivateLeafFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem privateLeafOldVertex_val {n t : ℕ}
    (vertex : Fin n) :
    (privateLeafOldVertex (t := t) vertex).val = vertex.val := by
  rfl

private theorem privateLeafTip_val {n t : ℕ}
    (vertex : Fin n) (leaf : Fin t) :
    (privateLeafTip vertex leaf).val =
      n + (finProdFinEquiv (vertex, leaf)).val := by
  rfl

/-- The raw leaf block agrees with the finite-indexed private-leaf edge
block, including zero multiplicity. -/
private theorem rawPrivateLeafRow_eq_semantic
    (n t : ℕ) :
    (List.range (n * t)).map (rawLeafConstraint n t) =
      (List.ofFn (fun index : Fin (n * t) =>
        let pair := finProdFinEquiv.symm index
        (privateLeafOldVertex (t := t) pair.1,
         privateLeafTip pair.1 pair.2))).map fun edge =>
          ({ label := 0,
             scope := [edge.1.val, edge.2.val] } : RawConstraint) := by
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro index _
  simp only [rawLeafConstraint,
    privateLeafOldVertex_val, privateLeafTip_val]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Physical raw output equals the checked private-leaf graph word. -/
theorem rawPrivateLeafFieldsProgram_eq_semantic
    (source : Code) (t : ℕ) :
    rawPrivateLeafFieldsProgram.run
      (source.val.serialise, t) =
      (privateLeafGraphCode (edgesOfCode source) t).val.serialise := by
  rw [rawPrivateLeafFieldsProgram_run]
  change
    (source.val.variableCount + source.val.variableCount * t,
      source.val.constraints ++
        (List.range (source.val.variableCount * t)).map
          (rawLeafConstraint source.val.variableCount t)) =
    (source.val.variableCount + source.val.variableCount * t,
      (privateLeafEdges (edgesOfCode source) t).map fun edge =>
        ({ label := 0,
           scope := [edge.1.val, edge.2.val] } : RawConstraint))
  rw [source_constraints_eq_edge_rows]
  simp only [privateLeafEdges, List.map_append,
    List.map_map]
  rw [rawPrivateLeafRow_eq_semantic]
  simp [privateLeafOldVertex_val, Function.comp_def]

/-- Standard-TM2 checked private-leaf writer with unary multiplicity. -/
noncomputable def privateLeafGraphCodeProgram :
    Program (Code × ℕ) Code
      (prodBitEncoding bitEncoding U) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding U) bitEncoding
      (fun input : Code × ℕ =>
        privateLeafGraphCode (edgesOfCode input.1) input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × ℕ =>
        (input.1.val.serialise, input.2))
      (function := fun input : Code × ℕ =>
        privateLeafGraphCode (edgesOfCode input.1) input.2)
      (raw := rawPrivateLeafFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, t⟩
      change Fields.encode (rawPrivateLeafFieldsProgram.run
        (source.val.serialise, t)) =
        Fields.encode
          (privateLeafGraphCode (edgesOfCode source) t).val.serialise
      rw [rawPrivateLeafFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `privateLeafGraphCodeProgram` computes `privateLeafGraphCode`. -/
@[simp] theorem privateLeafGraphCodeProgram_run
    (source : Code) (t : ℕ) :
    privateLeafGraphCodeProgram.run (source, t) =
      privateLeafGraphCode (edgesOfCode source) t := rfl

end SymPlGH.Problem.GraphMatrix
