module

public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceNumeric
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.GraphDegreeMachines
public import PlanarHom.RuntimePolynomialEvaluationMachines
public import PlanarHom.LocalListRecode
public import PlanarHom.ListMapMachines
public import PlanarHom.ListContextMachines
public import PlanarHom.UnaryRangeMachines
public import PlanarHom.ListReverseMachines

/-!
# Polynomial-time incidence-mark writer

The fixed edge list is scanned once for each shore vertex. Each count
prints a row of zero unary-mark labels. Nested lists are recoded into
the official fielded public word by the checked serializer.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

private abbrev U := unaryNatBitEncoding
abbrev TwoSortedIncidenceWriter.N := natBitEncoding
open TwoSortedIncidenceWriter
private abbrev NN := prodBitEncoding N N
private abbrev LNN := listBitEncoding NN
private abbrev tupleBits := prodBitEncoding U (prodBitEncoding U LNN)
abbrev TwoSortedIncidenceWriter.graphBits := publicInputBits
abbrev TwoSortedIncidenceWriter.rowsBits := listBitEncoding (listBitEncoding N)
private abbrev sourceTuple := BitEncoding.ofLocal tupleBits
private abbrev sourceNat := BitEncoding.nat
private abbrev sourcePair := sourceNat.prod sourceNat

private theorem tuple_edges_fp :
    FP sourceTuple sourcePair.list
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.2) := by
  let tail := FP.ofLocalProgram (projectSecond U (prodBitEncoding U LNN))
  let edges := tail.comp (FP.ofLocalProgram (projectSecond U LNN))
  exact edges.comp numericEdgeList_to_source

private theorem tuple_left_count_fp :
    FP sourceTuple BitEncoding.unaryNat
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.1) := by
  exact (FP.ofLocalProgram
    (projectFirst U (prodBitEncoding U LNN))).comp
      PlanarHom.SourceUnaryRecode.fp_recode

private theorem tuple_right_count_fp :
    FP sourceTuple BitEncoding.unaryNat
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.1) := by
  let tail := FP.ofLocalProgram (projectSecond U (prodBitEncoding U LNN))
  exact (tail.comp (FP.ofLocalProgram (projectFirst U LNN))).comp
    PlanarHom.SourceUnaryRecode.fp_recode

private theorem source_count_to_zero_row :
    FP BitEncoding.unaryNat sourceNat.list
      (fun n => List.replicate n 0) := by
  let p := (fp_id BitEncoding.unaryNat).pair
    (fp_const BitEncoding.unaryNat sourceNat 0)
  exact p.comp (PlanarHom.RuntimePolynomialEvaluationMachines.fp_replicate sourceNat)

private theorem sourceRowsToLocal :
    FP sourceNat.list.list (BitEncoding.ofLocal rowsBits)
      (id : MarkRows → MarkRows) := by
  let localRow := BitEncoding.ofLocal (listBitEncoding N)
  let mapRows := PlanarHom.ListMapMachines.fp_map
    sourceNat.list localRow id
      (PlanarHom.LocalListRecode.fp_recode sourceNat)
  have h := mapRows.comp (PlanarHom.LocalListRecode.fp_recode localRow)
  exact h.congr (by intro rows; simp)

private theorem tuple_incidence_rows_fp
    (count : ℕ × (ℕ × List (ℕ × ℕ)) → ℕ)
    (endpoint : ℕ × ℕ → ℕ)
    (hCount : FP sourceTuple BitEncoding.unaryNat count)
    (hEndpoint : FP sourcePair sourceNat endpoint) :
    FP sourceTuple (BitEncoding.ofLocal rowsBits)
      (fun p => (List.range (count p)).map fun vertex =>
        List.replicate
          (((p.2.2.map endpoint).filter
            (fun value => decide (value = vertex))).length) 0) := by
  let endpoints := tuple_edges_fp.comp
    (PlanarHom.ListMapMachines.fp_map sourcePair sourceNat
      endpoint hEndpoint)
  let range := (hCount.comp PlanarHom.UnaryRangeMachines.fp_range).comp
    (PlanarHom.ListReverseMachines.fp_reverse sourceNat)
  let counts := (endpoints.pair range).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      sourceNat.list sourceNat BitEncoding.unaryNat _
      PlanarHom.GraphDegreeMachines.fp_count)
  let rows := counts.comp
    (PlanarHom.ListMapMachines.fp_map BitEncoding.unaryNat
      sourceNat.list _ source_count_to_zero_row)
  exact (rows.comp sourceRowsToLocal).congr (by
    intro p
    simp [Function.comp_def])

private theorem tuple_left_rows_fp :
    FP sourceTuple (BitEncoding.ofLocal rowsBits)
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) =>
        (List.range p.1).map fun vertex =>
          List.replicate
            ((p.2.2.filter (fun edge => decide (edge.1 = vertex))).length) 0) := by
  let projection := fp_fst sourceNat sourceNat
  have h := tuple_incidence_rows_fp
    (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.1)
    Prod.fst tuple_left_count_fp projection
  exact h.congr (by intro p; simp [List.filter_map, Function.comp_def])

private theorem tuple_right_rows_fp :
    FP sourceTuple (BitEncoding.ofLocal rowsBits)
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) =>
        (List.range p.2.1).map fun vertex =>
          List.replicate
            ((p.2.2.filter (fun edge => decide (edge.2 = vertex))).length) 0) := by
  let projection := fp_snd sourceNat sourceNat
  have h := tuple_incidence_rows_fp
    (fun p : ℕ × (ℕ × List (ℕ × ℕ)) => p.2.1)
    Prod.snd tuple_right_count_fp projection
  exact h.congr (by intro p; simp [List.filter_map, Function.comp_def])

theorem numeric_left_rows_fp :
    FP (BitEncoding.ofLocal graphNumericEncoding)
      (BitEncoding.ofLocal rowsBits)
      GraphCode.leftIncidenceRows := by
  have h := FP.transportInput
    (ea := BitEncoding.ofLocal graphNumericEncoding)
    (fun g : GraphCode => (g.leftVertices, (g.rightVertices, g.edges)))
    (by intro g; rfl) tuple_left_rows_fp
  exact h.congr (by intro g; cases g; rfl)

theorem numeric_right_rows_fp :
    FP (BitEncoding.ofLocal graphNumericEncoding)
      (BitEncoding.ofLocal rowsBits)
      GraphCode.rightIncidenceRows := by
  have h := FP.transportInput
    (ea := BitEncoding.ofLocal graphNumericEncoding)
    (fun g : GraphCode => (g.leftVertices, (g.rightVertices, g.edges)))
    (by intro g; rfl) tuple_right_rows_fp
  exact h.congr (by intro g; cases g; rfl)

theorem plane_graph_to_numeric_fp :
    FP (BitEncoding.ofLocal graphBits)
      (BitEncoding.ofLocal graphNumericEncoding)
      (fun graph : PlaneInput => graph.val) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      graphBits.encode encodePlaneInput
      (id : PlaneInput → PlaneInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hpublic : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput graphNumericEncoding.encode
      (fun graph : PlaneInput => graph.val)) := by
    obtain ⟨machine⟩ := GraphCode.public_to_numeric_polytime
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro graph
    simpa only [encodePlaneInput, id_eq] using
      machine.outputsFun graph.val
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hpublic

def TwoSortedIncidenceWriter.leftRowsProgram :
    Program PlaneInput MarkRows graphBits rowsBits :=
  (plane_graph_to_numeric_fp.comp numeric_left_rows_fp).toLocalProgram
    rowsBits (by intro rows; rfl)

def TwoSortedIncidenceWriter.rightRowsProgram :
    Program PlaneInput MarkRows graphBits rowsBits :=
  (plane_graph_to_numeric_fp.comp numeric_right_rows_fp).toLocalProgram
    rowsBits (by intro rows; rfl)

/-- Produce both numeric incidence tables alongside the input graph.
Every list operation is realized by a checked standard TM2 machine. -/
def incidenceGaugeRecordProgram :
    Program PlaneInput (PlaneInput × (MarkRows × MarkRows))
      graphBits canonicalRecordBits :=
  (Program.identity graphBits).fanout
    (leftRowsProgram.fanout rightRowsProgram)

/-- The program computes the incidence gauge record of the input. -/
@[simp] theorem incidenceGaugeRecordProgram_run (input : PlaneInput) :
    incidenceGaugeRecordProgram.run input =
      incidenceGaugeRecord input := by
  rfl

/-- The physical writer prints the official bitized fielded input with
one unary mark for every edge incidence. -/
def incidenceGaugeInputProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftGauge : Fin leftColours → P.field.K)
    (rightGauge : Fin rightColours → P.field.K) :
    Program PlaneInput
      (FieldedInput (gaugeFieldPresentation P leftGauge rightGauge))
      graphBits (fieldedInputBits
        (gaugeFieldPresentation P leftGauge rightGauge)) :=
  (certifiedRecordToFieldedProgram
    (gaugeFieldPresentation P leftGauge rightGauge)).comp
    (incidenceGaugeRecordProgram.certifyOutput (by
      intro input
      rw [incidenceGaugeRecordProgram_run,
        incidenceGaugeRecord_eq_publicRecord P leftGauge rightGauge]
      exact (incidenceGaugeInput P leftGauge rightGauge input).publicRecord_valid))

/-- Running `incidenceGaugeInputProgram` on `input` returns `incidenceGaugeInput P leftGauge
    rightGauge input`. -/
@[simp] theorem incidenceGaugeInputProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftGauge : Fin leftColours → P.field.K)
    (rightGauge : Fin rightColours → P.field.K)
    (input : PlaneInput) :
    (incidenceGaugeInputProgram P leftGauge rightGauge).run input =
      incidenceGaugeInput P leftGauge rightGauge input := by
  apply FieldedInput.publicRecord_injective
    (gaugeFieldPresentation P leftGauge rightGauge)
  simpa [incidenceGaugeInputProgram, Program.comp_run,
    incidenceGaugeRecordProgram_run] using
    (incidenceGaugeRecord_eq_publicRecord P leftGauge rightGauge input)

end
end SymPlGH.TwoSorted
