module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedUnionWriter
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Print a unary number of copies of a fixed marked diagram

Each copy has one offset for each shore and retains the original
order of edge occurrences and mark rows. The count is supplied
in unary, so every printed copy is paid for by the input length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)

def emptyPlane : PlaneInput := by
  let g : GraphCode := ⟨0,0,[]⟩
  have valid : g.Valid := fun e => e.elim0
  letI : IsEmpty (Fin g.edges.length) := by dsimp [g]; infer_instance
  exact ⟨g,valid,fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (g.toGraph valid)))⟩

variable {l r : ℕ} {P : Presentation l r}

/-- Literal copies in increasing offset order, including the empty word. -/
def FieldedInput.repeatDiagram (input : FieldedInput P) : ℕ → FieldedInput P
  | 0 => ⟨emptyPlane,Fin.elim0,Fin.elim0⟩
  | k+1 => (input.repeatDiagram k).disjointUnion input

abbrev U_repeatMarkedDiagramProgram := unaryNatBitEncoding
abbrev N_repeatMarkedDiagramProgram := natBitEncoding
abbrev RepeatMarkedDiagramProgram.Edge := prodBitEncoding N_repeatMarkedDiagramProgram N_repeatMarkedDiagramProgram
open RepeatMarkedDiagramProgram
abbrev RepeatMarkedDiagramProgram.Edges := listBitEncoding Edge
abbrev RepeatMarkedDiagramProgram.Mark := listBitEncoding N_repeatMarkedDiagramProgram
abbrev RepeatMarkedDiagramProgram.Marks := listBitEncoding Mark
private abbrev MarkPair := prodBitEncoding Marks Marks

variable (input : FieldedInput P)

/-- The `k`-fold repeated diagram has `k` times as many left vertices. -/
@[simp] theorem FieldedInput.repeatDiagram_left (k : ℕ) :
    (input.repeatDiagram k).graph.val.leftVertices = k * input.graph.val.leftVertices := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change (input.repeatDiagram k).graph.val.leftVertices + input.graph.val.leftVertices = _
    rw [ih,Nat.succ_mul]

/-- The `k`-fold repeated diagram has `k` times as many right vertices. -/
@[simp] theorem FieldedInput.repeatDiagram_right (k : ℕ) :
    (input.repeatDiagram k).graph.val.rightVertices = k * input.graph.val.rightVertices := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change (input.repeatDiagram k).graph.val.rightVertices + input.graph.val.rightVertices = _
    rw [ih,Nat.succ_mul]

/-- The endpoints in one copy, at its own offset on both shores. -/
def FieldedInput.diagramCopyEdges (i : ℕ) : List (ℕ × ℕ) :=
  input.graph.val.edges.map (fun e =>
    (i * input.graph.val.leftVertices + e.1,i * input.graph.val.rightVertices + e.2))

/-- The repeated diagram has the edges of all its copies. -/
theorem FieldedInput.repeatDiagram_edges (k : ℕ) :
    (input.repeatDiagram k).graph.val.edges = (List.range k).flatMap input.diagramCopyEdges := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FieldedInput.repeatDiagram,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change (input.repeatDiagram k).graph.val.edges ++
      input.graph.val.edges.map (fun e => ((input.repeatDiagram k).graph.val.leftVertices + e.1,
        (input.repeatDiagram k).graph.val.rightVertices + e.2)) = _
    rw [ih,input.repeatDiagram_left,input.repeatDiagram_right]
    rfl

theorem repeatDiagram_marks (k : ℕ) :
    (input.repeatDiagram k).publicRecord.2 =
      ((List.replicate k input.publicRecord.2.1).flatten,
       (List.replicate k input.publicRecord.2.2).flatten) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FieldedInput.repeatDiagram,FieldedInput.publicRecord_disjointUnion,ih,
      List.replicate_succ',List.replicate_succ',List.flatten_append,List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]

def unaryCopies (size : ℕ) : Program ℕ ℕ U_repeatMarkedDiagramProgram U_repeatMarkedDiagramProgram :=
  (framedListLengthUnary unitBitEncoding).comp
    ((repeatFramedListByUnary unitBitEncoding).comp
      ((constant U_repeatMarkedDiagramProgram (listBitEncoding unitBitEncoding) (List.replicate size ())).fanout (Program.identity U_repeatMarkedDiagramProgram)))

theorem unaryCopies_run (size k : ℕ) : (unaryCopies size).run k = k * size := by
  simp [unaryCopies,Nat.mul_comm]

def shiftedEdgeRow : Program ℕ (List (ℕ × ℕ)) N_repeatMarkedDiagramProgram Edges :=
  let scaled (size : ℕ) := multiplication.comp ((Program.identity N_repeatMarkedDiagramProgram).fanout (constant N_repeatMarkedDiagramProgram N_repeatMarkedDiagramProgram size))
  let atEdge (edge : ℕ × ℕ) :=
    (add.comp ((scaled input.graph.val.leftVertices).fanout (constant N_repeatMarkedDiagramProgram N_repeatMarkedDiagramProgram edge.1))).fanout
      (add.comp ((scaled input.graph.val.rightVertices).fanout (constant N_repeatMarkedDiagramProgram N_repeatMarkedDiagramProgram edge.2)))
  listFixedPrograms N_repeatMarkedDiagramProgram Edge (input.graph.val.edges.map atEdge)

theorem shiftedEdgeRow_run (i : ℕ) :
    (shiftedEdgeRow input).run i = input.diagramCopyEdges i := by
  simp [shiftedEdgeRow,FieldedInput.diagramCopyEdges,List.map_map,Function.comp_def]

def diagramRows :
    Program ℕ (ℕ × (ℕ × List (ℕ × ℕ))) U_repeatMarkedDiagramProgram (prodBitEncoding U_repeatMarkedDiagramProgram (prodBitEncoding U_repeatMarkedDiagramProgram Edges)) :=
  (unaryCopies input.graph.val.leftVertices).fanout
    ((unaryCopies input.graph.val.rightVertices).fanout
      ((flattenFramedList Edge).comp ((mapFramedList (shiftedEdgeRow input)).comp unaryRange)))

def repeatDiagramNumericProgram : Program ℕ GraphCode U_repeatMarkedDiagramProgram graphNumericEncoding :=
  Program.ofPolytime _ _ (fun k => (input.repeatDiagram k).graph.val) (by
    apply Complexity.PolytimeComputable.transport_encoding (inputMap := id) (raw := (diagramRows input).polytime)
    · intro k
      rfl
    · intro k
      change (prodBitEncoding U_repeatMarkedDiagramProgram (prodBitEncoding U_repeatMarkedDiagramProgram Edges)).encode ((diagramRows input).run k) =
        (prodBitEncoding U_repeatMarkedDiagramProgram (prodBitEncoding U_repeatMarkedDiagramProgram Edges)).encode
          ((input.repeatDiagram k).graph.val.leftVertices,
            ((input.repeatDiagram k).graph.val.rightVertices,(input.repeatDiagram k).graph.val.edges))
      simp only [diagramRows,Program.fanout_run,Program.comp_run,unaryCopies_run,flattenFramedList_run,
        mapFramedList_run,unaryRange_run,FieldedInput.repeatDiagram_left,
        FieldedInput.repeatDiagram_right,FieldedInput.repeatDiagram_edges,List.flatMap_def]
      have runs : (shiftedEdgeRow input).run = input.diagramCopyEdges := funext (shiftedEdgeRow_run input)
      rw [runs])

def repeatDiagramPlaneProgram : Program ℕ PlaneInput U_repeatMarkedDiagramProgram publicInputBits :=
  Program.ofPolytime _ _ (fun k => (input.repeatDiagram k).graph) (by
    let raw := GraphCode.numericToPublicProgram.comp (repeatDiagramNumericProgram input)
    apply Complexity.PolytimeComputable.transport_encoding (inputMap := id) (raw := raw.polytime)
    · intro k
      rfl
    · intro k
      rfl)

def repeatedMarkRows (rows : MarkRows) : Program ℕ MarkRows U_repeatMarkedDiagramProgram Marks :=
  (repeatFramedListByUnary Mark).comp ((constant U_repeatMarkedDiagramProgram Marks rows).fanout (Program.identity U_repeatMarkedDiagramProgram))

/-- Print each actual marked copy with the original row on each
vertex and the original edge occurrence in each shifted block. -/
def FieldedInput.repeatDiagramProgram : Program ℕ (FieldedInput P) U_repeatMarkedDiagramProgram (fieldedInputBits P) := by
  let marks := (repeatedMarkRows input.publicRecord.2.1).fanout (repeatedMarkRows input.publicRecord.2.2)
  let record : Program ℕ (PlaneInput × (MarkRows × MarkRows)) U_repeatMarkedDiagramProgram canonicalRecordBits :=
    ((repeatDiagramPlaneProgram input).fanout marks).transport
    (fun k => (input.repeatDiagram k).publicRecord) (by
      intro k
      change ((input.repeatDiagram k).graph,
        ((repeatedMarkRows input.publicRecord.2.1).run k,(repeatedMarkRows input.publicRecord.2.2).run k)) = _
      simp only [repeatedMarkRows,Program.comp_run,Program.fanout_run,constant_run,Program.identity_run,
        repeatFramedListByUnary_run]
      exact Prod.ext rfl (repeatDiagram_marks input k).symm)
  let correct := record.certifyOutput (fun k => (input.repeatDiagram k).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram P).comp correct).transport (input.repeatDiagram) (by
    intro k
    apply FieldedInput.publicRecord_injective P
    rw [Program.comp_run,certifiedRecordToFieldedProgram_run,CertifiedFieldedRecord.toFieldedInput_publicRecord]
    rfl)

/-- The repeat program computes the repeated diagram. -/
@[simp] theorem FieldedInput.repeatDiagramProgram_run (k : ℕ) :
    input.repeatDiagramProgram.run k = input.repeatDiagram k := rfl

end SymPlGH.TwoSorted
