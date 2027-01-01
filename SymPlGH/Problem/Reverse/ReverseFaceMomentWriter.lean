module

public import SymPlGH.Problem.Reverse.ReverseFacePublicEvenQuery
public import SymPlGH.Problem.ConjugateEdgeEvenFiniteQuery
public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.UnaryRange
public import PlanarHom.LocalListRecode

/-!
# Freely placed fields on the paid reverse face query

The Eulerian mixed word supplies the old graph, its edge signs and the
ordered unary occurrences. The paid face writer is unchanged. Each
old mark stays at its original left vertex number, and all introduced
vertices have empty mark rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Bridge
open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.ConjugateInterpolation
open PlanarHom.Complexity

abbrev N_reverseFaceMomentWriter := natBitEncoding
abbrev U_reverseFaceMomentWriter := unaryNatBitEncoding
abbrev B_reverseFaceMomentWriter := boolBitEncoding
abbrev PairBits_reverseFaceMomentWriter := (BitEncoding.nat.prod BitEncoding.nat).toFinEncoding
abbrev Occurrences_reverseFaceMomentWriter := listBitEncoding PairBits_reverseFaceMomentWriter
abbrev Row_reverseFaceMomentWriter := listBitEncoding N_reverseFaceMomentWriter
abbrev Rows_reverseFaceMomentWriter := listBitEncoding Row_reverseFaceMomentWriter


variable {u : ℕ}

/-- Original ordered endpoints, with the planarity proof from the mixed input. -/
def reverseFaceMomentGraph (x : EvenPlaneInput u) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid x.val.underlying x.property.1.2

/-- Use the second binary label as a conjugation flag in the signed
language. Both labels have the forward interpretation in the plain language. -/
def reverseFaceMomentSource (signed : Bool) (x : EvenPlaneInput u) : ReverseFaceEvenSource := by
  let graph := reverseFaceMomentGraph x
  refine ⟨(graph, if signed then x.val.edges.map (fun e => decide (e.2.2 = 1)) else []),?_⟩
  intro v
  rw [SymPlGH.GHStatement.GraphCode.degree_eq_mixedDegree]
  have same : PlanarHom.GraphDegreeMachines.degree graph.val.toPlanarHomMixedCode v.val =
      PlanarHom.GraphDegreeMachines.degree x.val v.val := by
    simp only [PlanarHom.GraphDegreeMachines.degree_sum]
    simp [graph, reverseFaceMomentGraph, PlaneGraphInput.ofPlanarHomPlanarValid,
      PlanarCounting.Statement.GraphCode.ofPlanarHomCode,
      PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, MixedCode.underlying,
      List.map_map, Function.comp_def]
  rw [same]
  exact x.property.2 v

def ReverseFaceMomentWriter.graphProgram : Program (EvenPlaneInput u) PlaneGraphInput
    (evenPlaneBits u) SymPlGH.GHStatement.publicInputBits.toFinEncoding := by
  have graph := MixedCode.fp_underlying.comp planarHomGraph_to_publicBitized_polytime
  have certified : FP (BitEncoding.ofLocal (evenPlaneBits u))
      SymPlGH.GHStatement.publicInputBits reverseFaceMomentGraph := by
    exact (FP.transportInput Subtype.val (fun _ => rfl) graph).transportOutput (fun _ => rfl)
  exact certified.toLocalProgram _ (fun _ => rfl)
open ReverseFaceMomentWriter

def signsProgram (signed : Bool) :
    Program MixedCode (List Bool) MixedCode.encoding.toFinEncoding (listBitEncoding B_reverseFaceMomentWriter) := by
  if signed then
    let n := BitEncoding.nat
    let edge := n.prod (n.prod n)
    let label : Program (ℕ × (ℕ × ℕ)) ℕ edge.toFinEncoding N_reverseFaceMomentWriter :=
      ((PlanarHom.Complexity.PairProjectionMachines.fp_snd n (n.prod n)).comp
        (PlanarHom.Complexity.PairProjectionMachines.fp_snd n n)).toLocalProgram N_reverseFaceMomentWriter (fun _ => rfl)
    let one := constant edge.toFinEncoding N_reverseFaceMomentWriter 1
    let raw := (MixedCode.fp_edges.comp (PlanarHom.LocalListRecode.fp_recode edge)).toLocalProgram
      (listBitEncoding edge.toFinEncoding) (fun _ => rfl)
    exact (mapFramedList (equal.comp (label.fanout one))).comp raw
  else
    exact constant _ _ []

theorem signsProgram_run (signed : Bool) (x : MixedCode) :
    (signsProgram signed).run x =
      if signed then x.edges.map (fun e => decide (e.2.2 = 1)) else [] := by
  cases signed
  · rfl
  · rfl

/-- The certified projection to the exact public signed-face input. -/
def reverseFaceMomentSourceProgram (signed : Bool) :
    Program (EvenPlaneInput u) ReverseFaceEvenSource (evenPlaneBits u) reverseFaceEvenSourceBits := by
  let raw := graphProgram.fanout ((signsProgram signed).restrictInput
    (predicate := fun g => g.PlanarValid 2 u ∧ EvenDegree g))
  have read (x : EvenPlaneInput u) : raw.run x = (reverseFaceMomentSource signed x).val := by
    change (reverseFaceMomentGraph x,(signsProgram signed).run x.val) = _
    rw [signsProgram_run]
    rfl
  exact (raw.transport _ read).certifyOutput (fun x => (reverseFaceMomentSource signed x).property)

/-- Running `reverseFaceMomentSourceProgram` on `x` returns `reverseFaceMomentSource signed x`. -/
@[simp] theorem reverseFaceMomentSourceProgram_run (signed : Bool) (x : EvenPlaneInput u) :
    (reverseFaceMomentSourceProgram signed).run x = reverseFaceMomentSource signed x := rfl

/-- The original face traversal and paid-column ledger, with its
numerical output certified by the even graph's plane promise. -/
def reverseFaceMomentEmitter (signed : Bool) :
    Program (EvenPlaneInput u) ReverseFaceEmitterOutput (evenPlaneBits u) reverseFaceEmitterOutputBits :=
  (reverseFacePublicEmitterProgram.restrictInput).comp (reverseFaceMomentSourceProgram signed)

/-- The moment emitter runs the public reverse face emitter on the moment source. -/
@[simp] theorem reverseFaceMomentEmitter_run (signed : Bool) (x : EvenPlaneInput u) :
    (reverseFaceMomentEmitter signed).run x =
      reverseFacePublicEmitterProgram.run (reverseFaceMomentSource signed x).val := rfl

/-- The moment emitter always emits a plane reverse face input. -/
theorem reverseFaceMomentEmitter_plane (signed : Bool) (x : EvenPlaneInput u) :
    ReverseFaceEmittedPlane ((reverseFaceMomentEmitter signed).run x) :=
  reverseFacePublicEmitter_plane _ (Classical.choose (reverseFaceMomentSource signed x).val.1.property)
    (reverseFaceMomentSource signed x).property

/-- Numeric old label row. Repetition and the printed order at each
vertex are preserved. This row is empty beyond the original vertices. -/
def reverseFaceMomentLabels (x : MixedCode) (v : ℕ) : List ℕ :=
  (x.unaries.filter (fun entry => decide (entry.1 = v))).map Prod.snd

def occurrencesProgram : Program MixedCode (List (ℕ × ℕ))
    MixedCode.encoding.toFinEncoding Occurrences_reverseFaceMomentWriter :=
  (MixedCode.fp_unaries.comp (PlanarHom.LocalListRecode.fp_recode
    (BitEncoding.nat.prod BitEncoding.nat))).toLocalProgram Occurrences_reverseFaceMomentWriter (fun _ => rfl)

def unarySiteProgram : Program (ℕ × ℕ) ℕ PairBits_reverseFaceMomentWriter N_reverseFaceMomentWriter :=
  (PlanarHom.Complexity.PairProjectionMachines.fp_fst BitEncoding.nat BitEncoding.nat).toLocalProgram
    N_reverseFaceMomentWriter (fun _ => rfl)

def unaryLabelProgram : Program (ℕ × ℕ) ℕ PairBits_reverseFaceMomentWriter N_reverseFaceMomentWriter :=
  (PlanarHom.Complexity.PairProjectionMachines.fp_snd BitEncoding.nat BitEncoding.nat).toLocalProgram
    N_reverseFaceMomentWriter (fun _ => rfl)

def momentRowProgram : Program (List (ℕ × ℕ) × ℕ) (List ℕ)
    (prodBitEncoding Occurrences_reverseFaceMomentWriter N_reverseFaceMomentWriter) Row_reverseFaceMomentWriter := by
  let context := prodBitEncoding Occurrences_reverseFaceMomentWriter N_reverseFaceMomentWriter
  let test := equal.comp ((unarySiteProgram.comp (projectSecond context PairBits_reverseFaceMomentWriter)).fanout
    ((projectSecond Occurrences_reverseFaceMomentWriter N_reverseFaceMomentWriter).comp (projectFirst context PairBits_reverseFaceMomentWriter)))
  let selected := retainedFramedFilter context PairBits_reverseFaceMomentWriter (projectFirst Occurrences_reverseFaceMomentWriter N_reverseFaceMomentWriter) test
  exact (mapFramedList unaryLabelProgram).comp selected

private theorem momentRowProgram_run (unaries : List (ℕ × ℕ)) (v : ℕ) :
    momentRowProgram.run (unaries,v) = (unaries.filter (fun entry => decide (entry.1 = v))).map Prod.snd := by
  simp only [momentRowProgram,Program.comp_run,mapFramedList_run,retainedFramedFilter_run,
    Program.fanout_run,projectFirst_run,projectSecond_run]
  rfl

abbrev IssuedBits := prodBitEncoding reverseFaceCertifiedEmissionBits Occurrences_reverseFaceMomentWriter

def issuedMomentProgram (signed : Bool) :
    Program (EvenPlaneInput u) (ReverseFaceCertifiedEmission × List (ℕ × ℕ)) (evenPlaneBits u) IssuedBits :=
  ((reverseFaceMomentEmitter signed).certifyOutput (reverseFaceMomentEmitter_plane signed)).fanout
    (occurrencesProgram.restrictInput (predicate := fun g => g.PlanarValid 2 u ∧ EvenDegree g))

def markRowsProgram :
    Program (ReverseFaceCertifiedEmission × List (ℕ × ℕ)) (MarkRows × MarkRows)
      IssuedBits (prodBitEncoding Rows_reverseFaceMomentWriter Rows_reverseFaceMomentWriter) := by
  let counts := ((projectFirst (prodBitEncoding U_reverseFaceMomentWriter U_reverseFaceMomentWriter) _).restrictInput
    (predicate := ReverseFaceEmittedPlane)).comp (projectFirst reverseFaceCertifiedEmissionBits Occurrences_reverseFaceMomentWriter)
  let left := (unaryRange.comp (projectFirst U_reverseFaceMomentWriter U_reverseFaceMomentWriter)).comp counts
  let right := (unaryRange.comp (projectSecond U_reverseFaceMomentWriter U_reverseFaceMomentWriter)).comp counts
  let marks := projectSecond reverseFaceCertifiedEmissionBits Occurrences_reverseFaceMomentWriter
  exact ((retainedWordRow momentRowProgram).comp (marks.fanout left)).fanout
    ((mapFramedList (constant N_reverseFaceMomentWriter Row_reverseFaceMomentWriter [])).comp right)

theorem markRowsProgram_run (input : ReverseFaceCertifiedEmission × List (ℕ × ℕ)) :
    markRowsProgram.run input =
      (((List.range input.1.val.1.1).map fun v =>
        (input.2.filter (fun entry => decide (entry.1 = v))).map Prod.snd),
        List.replicate input.1.val.1.2 []) := by
  simp only [markRowsProgram,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    Program.restrictInput_run,unaryRange_run,retainedWordRow_run,momentRowProgram_run,mapFramedList_run]
  rw [show (constant N_reverseFaceMomentWriter Row_reverseFaceMomentWriter []).run = (Function.const ℕ ([] : List ℕ)) from rfl,
    List.map_const,List.length_range]

/-- The actual pure paid graph with the unchanged left and right counts. -/
def reverseFaceMomentBareQuery (period : ℕ) (signed : Bool) :
    Program (EvenPlaneInput u) PlaneInput (evenPlaneBits u) SymPlGH.TwoSorted.publicInputBits :=
  (reverseFacePaidQueryProgram period).comp
    ((reverseFaceMomentEmitter signed).certifyOutput (reverseFaceMomentEmitter_plane signed))

/-- The bare moment query is the paid reverse face query of the emitted plane input. -/
@[simp] theorem reverseFaceMomentBareQuery_run (period : ℕ) (signed : Bool) (x : EvenPlaneInput u) :
    (reverseFaceMomentBareQuery period signed).run x = (reverseFacePaidQueryProgram period).run
      ⟨(reverseFaceMomentEmitter signed).run x,reverseFaceMomentEmitter_plane signed x⟩ := rfl

/-- The bare query has the vertex counts of the emitter. -/
theorem reverseFaceMomentBareQuery_counts (period : ℕ) (signed : Bool) (x : EvenPlaneInput u) :
    let graph := ((reverseFaceMomentBareQuery period signed).run x).val
    (graph.leftVertices,graph.rightVertices) = ((reverseFaceMomentEmitter signed).run x).1 := by
  simp [reverseFaceMomentBareQuery,reverseFacePaidQueryProgram_run,reverseFaceCertifiedFlags,
    FlaggedPlaneInput.replicateEdges,PlaneInput.replicateEdgeOccurrences,GraphCode.replicateEdgeOccurrences,
    reverseFaceEmittedCode]

attribute [local irreducible] reverseFaceMomentEmitter reverseFacePaidQueryProgram

variable {q : ℕ} (Q : Presentation q q)

/-- One invocation of the public face writer, with the original unary
rows on the old left vertex numbers. New left and all right rows are empty. -/
def reverseFaceMomentQueryProgram (period : ℕ) (signed : Bool) :
    Program (EvenPlaneInput Q.leftFields.length) (FieldedInput Q)
      (evenPlaneBits Q.leftFields.length) (fieldedInputBits Q) := by
  let issued := issuedMomentProgram (u := Q.leftFields.length) signed
  let graph := (reverseFacePaidQueryProgram period).comp (projectFirst reverseFaceCertifiedEmissionBits Occurrences_reverseFaceMomentWriter)
  let raw := (graph.fanout markRowsProgram).comp issued
  apply (certifiedRecordToFieldedProgram Q).comp (raw.certifyOutput ?_)
  intro x
  obtain ⟨left,right⟩ := Prod.mk.inj (reverseFaceMomentBareQuery_counts period signed x)
  change FieldedRecordValid Q
    ((reverseFaceMomentBareQuery period signed).run x,markRowsProgram.run (issued.run x))
  rw [markRowsProgram_run]
  change FieldedRecordValid Q
    ((reverseFaceMomentBareQuery period signed).run x,
      ((List.range ((reverseFaceMomentEmitter signed).run x).1.1).map (reverseFaceMomentLabels x.val),
        List.replicate ((reverseFaceMomentEmitter signed).run x).1.2 []))
  refine ⟨by simpa using left.symm,by simpa using right.symm,?_,?_⟩
  · intro row mem label hit
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨entry,entryMem,rfl⟩ := List.mem_map.mp hit
    exact (x.property.1.1.2 _ (List.mem_filter.mp entryMem).1).2
  · intro row mem label hit
    exact (List.not_mem_nil (List.eq_of_mem_replicate mem ▸ hit)).elim

/-- The graph of the moment query program is the bare moment query. -/
@[simp] theorem reverseFaceMomentQueryProgram_graph (period : ℕ) (signed : Bool)
    (x : EvenPlaneInput Q.leftFields.length) :
    ((reverseFaceMomentQueryProgram Q period signed).run x).graph =
      (reverseFaceMomentBareQuery period signed).run x := rfl

/-- The fielded query gives a literal mark-label read at each original
left number and empty rows at every new left and right vertex. -/
theorem reverseFaceMomentQueryProgram_rows (period : ℕ) (signed : Bool)
    (x : EvenPlaneInput Q.leftFields.length) :
    let query := (reverseFaceMomentQueryProgram Q period signed).run x
    (∀ v, (query.leftMarks v).map Fin.val = reverseFaceMomentLabels x.val v.val) ∧
      ∀ v, query.rightMarks v = [] := by
  intro query
  have record : query.publicRecord = (query.graph,markRowsProgram.run ((issuedMomentProgram signed).run x)) :=
    CertifiedFieldedRecord.toFieldedInput_publicRecord _
  rw [markRowsProgram_run] at record
  change query.publicRecord = (query.graph,
    ((List.range ((reverseFaceMomentEmitter signed).run x).1.1).map (reverseFaceMomentLabels x.val),
      List.replicate ((reverseFaceMomentEmitter signed).run x).1.2 [])) at record
  refine ⟨?_,?_⟩
  · intro v
    have bound := (Prod.mk.inj (reverseFaceMomentBareQuery_counts period signed x)).1
    have fit : v.val < ((reverseFaceMomentEmitter signed).run x).1.1 := by
      rw [← bound]
      exact v.isLt
    have read := congrArg (fun r : PlaneInput × (MarkRows × MarkRows) => r.2.1[v.val]?) record
    simp only [FieldedInput.publicRecord,List.getElem?_ofFn,v.isLt, dite_true,List.getElem?_map,
      List.getElem?_range, fit, Option.map_some, Option.some.injEq] at read
    exact read
  · intro v
    have bound := (Prod.mk.inj (reverseFaceMomentBareQuery_counts period signed x)).2
    have fit : v.val < ((reverseFaceMomentEmitter signed).run x).1.2 := by
      rw [← bound]
      exact v.isLt
    have read := congrArg (fun r : PlaneInput × (MarkRows × MarkRows) => r.2.2[v.val]?) record
    simp only [FieldedInput.publicRecord,List.getElem?_ofFn,v.isLt,dite_true,
      List.getElem?_replicate,fit, ite_true,Option.some.injEq] at read
    exact List.map_eq_nil_iff.mp read

end SymPlGH.ProjectingSpider
