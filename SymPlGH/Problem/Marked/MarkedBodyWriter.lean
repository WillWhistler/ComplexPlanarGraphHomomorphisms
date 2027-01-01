module

public import SymPlGH.Problem.Marked.MarkedBodyReadback
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# Polynomial-time numbering of a marked two-shore body

Read the two shores from their reserved tags, reindex each binary
occurrence, and gather the ordinary unary occurrences at each vertex.
The lists are traversed in their original order, with no compression
of repeated edges or marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedBodyCode

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.RadialPotts.Numeric
open SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

abbrev fields_markedBodyWriter (P : Presentation l r) := P.leftFields.length + P.rightFields.length

def MarkedBodyWriter.shoreVertices (u : ℕ) (g : MixedCode) (side : Bool) : List ℕ :=
  (List.range g.vertices).filter (fun v => numericSide u g v == side)
open MarkedBodyWriter

abbrev N_markedBodyWriter := BitEncoding.nat
private abbrev U := BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding
private abbrev NN := N_markedBodyWriter.prod N_markedBodyWriter
private abbrev Edge := N_markedBodyWriter.prod NN
private abbrev L := N_markedBodyWriter.list
private abbrev Shores := L.prod L
private abbrev LocalEdge := PlanarHom.LocalProductRecode.localProductEncoding N_markedBodyWriter N_markedBodyWriter
private abbrev LocalEdges := PlanarHom.LocalListRecode.localListEncoding LocalEdge
private abbrev LocalTail := PlanarHom.LocalProductRecode.localProductEncoding U LocalEdges

private theorem fp_rightTagged (u : ℕ) : FP encoding L (rightTagged u) := by
  have test : FP NN BitEncoding.bool (fun row : ℕ × ℕ => row.2 == u + 1) := by
    apply (fp_eq (fp_snd N_markedBodyWriter N_markedBodyWriter) (fp_const NN N_markedBodyWriter (u+1))).congr
    intro row
    simp [Bool.beq_eq_decide_eq]
  exact (fp_unaries.comp (PlanarHom.ListFilterMachines.fp_filter NN _ test)).comp
    (PlanarHom.ListMapMachines.fp_map NN N_markedBodyWriter Prod.fst (fp_fst N_markedBodyWriter N_markedBodyWriter))

private theorem fp_shoreVertices (u : ℕ) (side : Bool) :
    FP encoding L (fun g => shoreVertices u g side) := by
  let C := L.prod N_markedBodyWriter
  have member : FP C BitEncoding.bool (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) :=
    ((fp_snd L N_markedBodyWriter).pair (fp_fst L N_markedBodyWriter)).comp PlanarHom.GraphComponentMachines.fp_mem
  have test : FP C BitEncoding.bool (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1) == side) :=
    member.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool (fun b => b == side))
  exact ((fp_rightTagged u).pair (fp_vertices.comp PlanarHom.UnaryArithmeticMachines.fp_range)).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext _ _
      (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1) == side) test)

def MarkedBodyWriter.reindexEdge (rightVertices : List ℕ) (shores : List ℕ × List ℕ) (e : ℕ × (ℕ × ℕ)) :
    ℕ × ℕ :=
  if e.1 ∈ rightVertices then (shores.1.idxOf e.2.1, shores.2.idxOf e.1)
  else (shores.1.idxOf e.1, shores.2.idxOf e.2.1)

private abbrev EdgeContext := L.prod Shores

private theorem fp_reindexEdge :
    FP (EdgeContext.prod Edge) NN (fun p => reindexEdge p.1.1 p.1.2 p.2) := by
  let context := fp_fst EdgeContext Edge
  let rights := context.comp (fp_fst L Shores)
  let sides := context.comp (fp_snd L Shores)
  let occ := fp_snd EdgeContext Edge
  let a := occ.comp (fp_fst N_markedBodyWriter NN)
  let b := (occ.comp (fp_snd N_markedBodyWriter NN)).comp (fp_fst N_markedBodyWriter N_markedBodyWriter)
  let left := sides.comp (fp_fst L L)
  let right := sides.comp (fp_snd L L)
  have test := (a.pair rights).comp PlanarHom.GraphComponentMachines.fp_mem
  have leftA := (a.pair left).comp PlanarHom.GraphComponentMachines.fp_index
  have leftB := (b.pair left).comp PlanarHom.GraphComponentMachines.fp_index
  have rightA := (a.pair right).comp PlanarHom.GraphComponentMachines.fp_index
  have rightB := (b.pair right).comp PlanarHom.GraphComponentMachines.fp_index
  exact test.ite (leftB.pair rightA) (leftA.pair rightB)

def MarkedBodyWriter.numericGraph (u : ℕ) (g : MixedCode) : GraphCode where
  leftVertices := (shoreVertices u g false).length
  rightVertices := (shoreVertices u g true).length
  edges := g.edges.map (reindexEdge (rightTagged u g) (shoreVertices u g false, shoreVertices u g true))

theorem fp_numericGraph (u : ℕ) :
    FP encoding (BitEncoding.ofLocal graphNumericEncoding) (numericGraph u) := by
  have count (s : Bool) : FP encoding U (fun g => (shoreVertices u g s).length) :=
    (((fp_shoreVertices u s).comp (PlanarHom.ListUnaryLengthMachine.fp_length N_markedBodyWriter)).comp
      PlanarHom.LocalUnaryRecode.fp_recode)
  let context := (fp_rightTagged u).pair ((fp_shoreVertices u false).pair (fp_shoreVertices u true))
  have edges := (context.pair fp_edges).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext EdgeContext Edge NN
      (fun p => reindexEdge p.1.1 p.1.2 p.2) fp_reindexEdge)
  have localEdges : FP encoding LocalEdges
      (fun g => g.edges.map (reindexEdge (rightTagged u g) (shoreVertices u g false, shoreVertices u g true))) := by
    have h := (edges.comp (PlanarHom.ListMapMachines.fp_map NN LocalEdge id
      (PlanarHom.LocalProductRecode.fp_recode N_markedBodyWriter N_markedBodyWriter))).comp (PlanarHom.LocalListRecode.fp_recode LocalEdge)
    exact h.congr (fun _ => by simp)
  let tail := ((count true).pair localEdges).comp
    (PlanarHom.LocalProductRecode.fp_recode U LocalEdges)
  let record := ((count false).pair tail).comp (PlanarHom.LocalProductRecode.fp_recode U LocalTail)
  exact record.transportOutput (g := numericGraph u) (fun _ => rfl)

abbrev MarkedBodyWriter.side (input : MarkedBodyCode P) : Fin input.ordinaryInput.val.vertices → Bool :=
  fun v => numericSide (fields_markedBodyWriter P) input.val v.val

private theorem shoreVertices_left (input : MarkedBodyCode P) :
    shoreVertices (fields_markedBodyWriter P) input.val false =
      ((leftVertexSet input.ordinaryInput (side input)).sort (· ≤ ·)).map Fin.val := by
  unfold shoreVertices
  rw [SymPlGH.GHStatement.range_filter_eq_finset_sort_map]
  simp [leftVertexSet, Bool.beq_eq_decide_eq]
  rfl

private theorem shoreVertices_right (input : MarkedBodyCode P) :
    shoreVertices (fields_markedBodyWriter P) input.val true =
      (((leftVertexSet input.ordinaryInput (side input))ᶜ).sort (· ≤ ·)).map Fin.val := by
  unfold shoreVertices
  rw [SymPlGH.GHStatement.range_filter_eq_finset_sort_map]
  congr 2
  ext v
  simp [leftVertexSet, Bool.beq_eq_decide_eq, Finset.mem_filter]
  change _ ↔ v ∈ Finset.univ.filter (fun w : Fin input.val.vertices => side input w = true)
  simp
  exact fun _ => Finset.mem_univ _

/-- The ordinary input of a marked body code has as many edges as the code. -/
theorem edgeLength (input : MarkedBodyCode P) :
    input.ordinaryInput.val.edges.length = input.val.edges.length := List.length_map _

/-- Reading a raw edge. -/
theorem raw_edge_read (input : MarkedBodyCode P) (e : Fin input.ordinaryInput.val.edges.length) :
    let raw := input.ordinaryInput.val.toGraph (Classical.choose input.ordinaryInput.property)
    let record := input.val.edges.get (Fin.cast (edgeLength input) e)
    ((raw.src e).val, (raw.dst e).val) = (record.1,record.2.1) := by
  change (input.val.edges.map (fun a => (a.1,a.2.1)))[e.val]'_ = _
  rw [List.getElem_map]
  rfl

theorem numericGraph_eq (input : MarkedBodyCode P) :
    numericGraph (fields_markedBodyWriter P) input.val = input.numbered.val := by
  let p := input.ordinaryInput
  let raw := p.val.toGraph (Classical.choose p.property)
  change numericGraph (fields_markedBodyWriter P) input.val = numberedCode p (side input)
  rw [numericGraph, numberedCode, GraphCode.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [shoreVertices_left input]
    simp [leftVertexCount, p]
  · rw [shoreVertices_right input]
    simp [rightVertexCount, p]
  · apply List.ext_get
    · rw [List.length_map, List.length_ofFn, edgeLength input]
    · intro n left right
      let e : Fin p.val.edges.length := ⟨n, by simpa only [List.length_ofFn] using right⟩
      let record := input.val.edges.get (Fin.cast (edgeLength input) e)
      have read : ((raw.src e).val, (raw.dst e).val) = (record.1,record.2.1) :=
        raw_edge_read input e
      have srcRead : (raw.src e).val = record.1 := congrArg Prod.fst read
      have dstRead : (raw.dst e).val = record.2.1 := congrArg Prod.snd read
      have orientedSrc := orientedGraph_src_false p (side input) input.ordinaryInput_proper e
      have orientedDst := orientedGraph_dst_true p (side input) input.ordinaryInput_proper e
      change (input.val.edges.map _).get _ = (List.ofFn _).get _
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      change reindexEdge (rightTagged (fields_markedBodyWriter P) input.val)
          (shoreVertices (fields_markedBodyWriter P) input.val false, shoreVertices (fields_markedBodyWriter P) input.val true) record =
        (leftTagNumber (shoreTag p (side input) ((orientedGraph p (side input)).src e)),
          rightTagNumber (shoreTag p (side input) ((orientedGraph p (side input)).dst e)))
      rw [SymPlGH.GHStatement.leftTagNumber_eq_vertexList_idxOf p (side input) _ orientedSrc,
        SymPlGH.GHStatement.rightTagNumber_eq_vertexList_idxOf p (side input) _ orientedDst]
      rw [shoreVertices_left input, shoreVertices_right input]
      have decision : side input (raw.src e) =
          decide (record.1 ∈ rightTagged (fields_markedBodyWriter P) input.val) := by
        change numericSide (fields_markedBodyWriter P) input.val (raw.src e).val = _
        rw [srcRead]
        rfl
      have flip : edgeFlip p (side input) e =
          decide (record.1 ∈ rightTagged (fields_markedBodyWriter P) input.val) := decision
      by_cases right : record.1 ∈ rightTagged (fields_markedBodyWriter P) input.val <;>
        simp only [reindexEdge, orientedGraph, PlanarCounting.Statement.MultiGraph.reorient,
          flip, right, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;>
        change _ = (List.idxOf _ _, List.idxOf _ _) <;>
        rw [← srcRead, ← dstRead]

private theorem fp_labelsAt (u : ℕ) : FP (encoding.prod N_markedBodyWriter) L (fun p => labelsAt u p.1 p.2) := by
  let v := fp_fst N_markedBodyWriter NN
  let marked := fp_snd N_markedBodyWriter NN
  let markedVertex := marked.comp (fp_fst N_markedBodyWriter N_markedBodyWriter)
  let markedLabel := marked.comp (fp_snd N_markedBodyWriter N_markedBodyWriter)
  have same := fp_eq v markedVertex
  have ordinary := fp_lt markedLabel (fp_const (N_markedBodyWriter.prod NN) N_markedBodyWriter u)
  have test : FP (N_markedBodyWriter.prod NN) BitEncoding.bool
      (fun p : ℕ × (ℕ × ℕ) => p.2.1 == p.1 && decide (p.2.2 < u)) := by
    apply ((same.pair ordinary).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate (fun p => p.1 && p.2))).congr
    intro x
    simp [Bool.beq_eq_decide_eq, eq_comm]
  let fixed := fp_snd encoding N_markedBodyWriter
  let unaries := (fp_fst encoding N_markedBodyWriter).comp fp_unaries
  have selected := (fixed.pair unaries).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_markedBodyWriter NN
      (fun p : ℕ × (ℕ × ℕ) => p.2.1 == p.1 && decide (p.2.2 < u)) test)
  exact selected.comp (PlanarHom.ListMapMachines.fp_map NN N_markedBodyWriter Prod.snd (fp_snd N_markedBodyWriter N_markedBodyWriter))

def numericMarkRows (u offset : ℕ) (g : MixedCode) (shore : Bool) : MarkRows :=
  (shoreVertices u g shore).map (fun v => (labelsAt u g v).map (· - offset))

abbrev MarkedBodyWriter.LocalRow := PlanarHom.LocalListRecode.localListEncoding N_markedBodyWriter
abbrev MarkedBodyWriter.LocalRows := PlanarHom.LocalListRecode.localListEncoding LocalRow

theorem fp_numericMarkRows (u offset : ℕ) (shore : Bool) :
    FP encoding LocalRows (fun g => numericMarkRows u offset g shore) := by
  let subtract := fp_sub (fp_id N_markedBodyWriter) (fp_const N_markedBodyWriter N_markedBodyWriter offset)
  have row := ((fp_labelsAt u).comp (PlanarHom.ListMapMachines.fp_map N_markedBodyWriter N_markedBodyWriter _ subtract)).comp
    (PlanarHom.LocalListRecode.fp_recode N_markedBodyWriter)
  have rows := ((fp_id encoding).pair (fp_shoreVertices u shore)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext encoding N_markedBodyWriter LocalRow
      (fun p => (labelsAt u p.1 p.2).map (· - offset)) row)
  exact (rows.comp (PlanarHom.LocalListRecode.fp_recode LocalRow)).congr (fun _ => by simp [numericMarkRows])

theorem leftMarkRows_eq (input : MarkedBodyCode P) :
    numericMarkRows (fields_markedBodyWriter P) 0 input.val false = input.fieldedInput.publicRecord.2.1 := by
  change _ = List.ofFn (fun v : Fin input.numbered.val.leftVertices =>
    (input.fieldedInput.leftMarks v).map Fin.val)
  rw [numericMarkRows, shoreVertices_left input]
  rw [← Finset.listMap_orderEmbOfFin_finRange (leftVertexSet input.ordinaryInput (side input)) rfl]
  simp only [List.finRange, List.map_ofFn]
  congr 1
  funext v
  let i : Fin input.numbered.val.leftVertices := v
  change (labelsAt (fields_markedBodyWriter P) input.val (input.oldVertex (.inl i)).val).map (· - 0) =
    (input.fieldedInput.leftMarks i).map Fin.val
  rw [show (fun x : ℕ => x - 0) = id from funext Nat.sub_zero, List.map_id]
  exact (input.fieldedInput_leftMarks_read i).symm

theorem rightMarkRows_eq (input : MarkedBodyCode P) :
    numericMarkRows (fields_markedBodyWriter P) P.leftFields.length input.val true =
      input.fieldedInput.publicRecord.2.2 := by
  change _ = List.ofFn (fun v : Fin input.numbered.val.rightVertices =>
    (input.fieldedInput.rightMarks v).map Fin.val)
  rw [numericMarkRows, shoreVertices_right input]
  rw [← Finset.listMap_orderEmbOfFin_finRange (leftVertexSet input.ordinaryInput (side input))ᶜ rfl]
  simp only [List.finRange, List.map_ofFn]
  congr 1
  funext v
  let i : Fin input.numbered.val.rightVertices := v
  exact (input.fieldedInput_rightMarks_read i).symm

/-- Read the exact marked query with its proof-erased typed record.
Old marks survive even at isolated vertices. -/
def fieldedInputProgram (P : Presentation l r) :
    Program (MarkedBodyCode P) (FieldedInput P) (markedBodyBits P) (fieldedInputBits P) := by
  let source := BitEncoding.ofLocal (markedBodyBits P)
  have numeric : FP source (BitEncoding.ofLocal graphNumericEncoding)
      (fun input : MarkedBodyCode P => numericGraph (fields_markedBodyWriter P) input.val) :=
    FP.transportInput Subtype.val (fun _ => rfl) (fp_numericGraph (fields_markedBodyWriter P))
  have printer := numeric.comp (FP.ofLocalProgram GraphCode.numericToPublicProgram)
  let graphBits := BitEncoding.ofLocal publicInputBits
  have graph : FP source graphBits (fun input : MarkedBodyCode P => input.numbered) := by
    apply printer.transportOutput
    intro input
    change SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
      (GraphCode.numericToPublicProgram.run (numericGraph (fields_markedBodyWriter P) input.val))) =
        SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode input.numbered.val)
    rw [GraphCode.numericToPublicProgram_run, numericGraph_eq]
  have left : FP source LocalRows (fun input : MarkedBodyCode P => input.fieldedInput.publicRecord.2.1) :=
    (FP.transportInput Subtype.val (fun _ => rfl) (fp_numericMarkRows (fields_markedBodyWriter P) 0 false)).congr leftMarkRows_eq
  have right : FP source LocalRows (fun input : MarkedBodyCode P => input.fieldedInput.publicRecord.2.2) :=
    (FP.transportInput Subtype.val (fun _ => rfl)
      (fp_numericMarkRows (fields_markedBodyWriter P) P.leftFields.length true)).congr rightMarkRows_eq
  let markBits := PlanarHom.LocalProductRecode.localProductEncoding LocalRows LocalRows
  have marks := (left.pair right).comp
    (PlanarHom.LocalProductRecode.fp_recode LocalRows LocalRows)
  have record := (graph.pair marks).comp
    (PlanarHom.LocalProductRecode.fp_recode graphBits markBits)
  have certified : FP source
      (BitEncoding.ofLocal (SymPlGH.BitEncoding.restrict canonicalRecordBits (FieldedRecordValid P)))
      (fun input => input.fieldedInput.certifiedRecord) :=
    record.transportOutput (by intro input; rfl)
  exact (certifiedRecordToFieldedProgram P).comp (certified.toLocalProgram _ (fun _ => rfl))

/-- The program computes the fielded input of a marked body code. -/
@[simp] theorem fieldedInputProgram_run (P : Presentation l r) (input : MarkedBodyCode P) :
    (fieldedInputProgram P).run input = input.fieldedInput := by
  change input.fieldedInput.certifiedRecord.toFieldedInput = input.fieldedInput
  exact FieldedInput.certifiedRecord_toFieldedInput _

end SymPlGH.TwoSorted.MarkedBodyCode
