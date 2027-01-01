module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGadgetGraphWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FramedListRepeat

/-!
# Fielded input writer for fixed two-sorted edge gadgets

The graph replacement keeps the old vertices. Their mark rows are kept
in their original order on each shore. Each source edge frame pays for
one copy of the private mark block on both shores.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.ShoreTyped

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

variable {I E : Type} {G : PlanarHom.TwoTerminal I E} [Fintype I] [Fintype E]

/-- Keep old mark rows and append one private mark block per host edge. -/
def appendPrivateRows {V : Type} {n m p : ℕ}
    (old : Fin n → V) (privateRows : Fin p → V) : Fin (n + m * p) → V :=
  Fin.append old (fun i => privateRows (finProdFinEquiv.symm i).2)

private theorem appendPrivateRows_ofFn {V : Type} {n m p : ℕ}
    (old : Fin n → V) (privateRows : Fin p → V) :
    List.ofFn (appendPrivateRows (m := m) old privateRows) =
      List.ofFn old ++ (List.replicate m (List.ofFn privateRows)).flatten := by
  unfold appendPrivateRows
  rw [List.ofFn_fin_append, List.ofFn_mul]
  congr 1
  rw [← List.ofFn_const (n := m)]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext e
  apply List.ofFn_inj.mpr
  funext i
  have hindex : (⟨e.val * p + i.val, by
    calc
      _ < (e.val + 1) * p := by simp [Nat.add_mul, i.isLt]
      _ ≤ _ := Nat.mul_le_mul_right _ e.isLt⟩ : Fin (m * p)) =
      finProdFinEquiv (e, i) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hindex, Equiv.symm_apply_apply]

private theorem appendPrivateRows_ofFn_map {V W : Type} {n m p : ℕ}
    (f : V → W) (old : Fin n → V) (privateRows : Fin p → V) :
    List.ofFn (fun v => f (appendPrivateRows (m := m) old privateRows v)) =
      List.ofFn (fun i => f (old i)) ++
        (List.replicate m (List.ofFn (fun i => f (privateRows i)))).flatten := by
  change List.ofFn (f ∘ appendPrivateRows (m := m) old privateRows) = _
  rw [← List.map_ofFn, appendPrivateRows_ofFn]
  simp only [List.map_append, List.map_flatten, List.map_replicate, List.map_ofFn,
    Function.comp_def]

/-- Replace each edge by the same strip, carrying the two fixed private
mark blocks. Original marks at the terminals are kept with their vertices. -/
def replaceFieldedInput {l r : ℕ} (P : Presentation r l)
    (g : ShoreTyped G false true) (drawing : PlanarHom.TwoTerminal.StripDrawing G)
    (left : Fin (Fintype.card g.RowPrivate) → List (Fin P.leftFields.length))
    (right : Fin (Fintype.card g.ColumnPrivate) → List (Fin P.rightFields.length))
    (input : FieldedInput P) : FieldedInput P where
  graph := g.replacePlaneInput drawing input.graph
  leftMarks := appendPrivateRows input.leftMarks left
  rightMarks := appendPrivateRows input.rightMarks right

abbrev TwoSortedEdgeGadgetFieldedWriter.CountBits := unaryNatBitEncoding
open TwoSortedEdgeGadgetFieldedWriter
abbrev TwoSortedEdgeGadgetFieldedWriter.EdgeBits := prodBitEncoding natBitEncoding natBitEncoding
abbrev TwoSortedEdgeGadgetFieldedWriter.RowBits := listBitEncoding natBitEncoding
abbrev TwoSortedEdgeGadgetFieldedWriter.RowsBits := listBitEncoding RowBits
abbrev TwoSortedEdgeGadgetFieldedWriter.MarkPairBits := prodBitEncoding RowsBits RowsBits

def graphEdgeCountProgram :
    Program GraphCode ℕ graphNumericEncoding CountBits :=
  Program.ofPolytime _ _ (fun g => g.edges.length) (by
    let edges := (projectSecond CountBits (listBitEncoding EdgeBits)).comp
      (projectSecond CountBits (prodBitEncoding CountBits (listBitEncoding EdgeBits)))
    apply PolytimeComputable.transport_encoding
      (inputMap := fun g : GraphCode => (g.leftVertices, g.rightVertices, g.edges))
      (function := fun g : GraphCode => g.edges.length)
      (raw := ((framedListLengthUnary EdgeBits).comp edges).polytime)
    · intro _
      rfl
    · intro _
      rfl)

def appendMarkBlocksProgram (block : MarkRows) :
    Program (MarkRows × ℕ) MarkRows (prodBitEncoding RowsBits CountBits) RowsBits := by
  let old := projectFirst RowsBits CountBits
  let count := projectSecond RowsBits CountBits
  let more := (repeatFramedListByUnary RowBits).comp
    ((constant (prodBitEncoding RowsBits CountBits) RowsBits block).fanout count)
  exact (appendFramedList RowBits).comp (old.fanout more)

@[simp] theorem appendMarkBlocksProgram_run
    (block old : MarkRows) (count : ℕ) :
    (appendMarkBlocksProgram block).run (old, count) =
      old ++ (List.replicate count block).flatten := by
  simp [appendMarkBlocksProgram]

theorem replaceFieldedInput_publicRecord {l r : ℕ} (P : Presentation r l)
    (g : ShoreTyped G false true) (drawing : PlanarHom.TwoTerminal.StripDrawing G)
    (left : Fin (Fintype.card g.RowPrivate) → List (Fin P.leftFields.length))
    (right : Fin (Fintype.card g.ColumnPrivate) → List (Fin P.rightFields.length))
    (input : FieldedInput P) :
    (g.replaceFieldedInput P drawing left right input).publicRecord =
      (g.replacePlaneInput drawing input.graph,
       input.publicRecord.2.1 ++ (List.replicate input.graph.val.edges.length
         (List.ofFn (fun i => (left i).map Fin.val))).flatten,
       input.publicRecord.2.2 ++ (List.replicate input.graph.val.edges.length
         (List.ofFn (fun i => (right i).map Fin.val))).flatten) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change List.ofFn (fun i => (appendPrivateRows (m := input.graph.val.edges.length)
      input.leftMarks left i).map Fin.val) = _
    exact appendPrivateRows_ofFn_map _ _ _
  · change List.ofFn (fun i => (appendPrivateRows (m := input.graph.val.edges.length)
      input.rightMarks right i).map Fin.val) = _
    exact appendPrivateRows_ofFn_map _ _ _

/-- Serialize the fielded replacement using the standard TM2
machines for graphs, edge counts and repeated fixed mark blocks. -/
def replaceFieldedProgram {l r : ℕ} (P : Presentation r l)
    (g : ShoreTyped G false true) (drawing : PlanarHom.TwoTerminal.StripDrawing G)
    (left : Fin (Fintype.card g.RowPrivate) → List (Fin P.leftFields.length))
    (right : Fin (Fintype.card g.ColumnPrivate) → List (Fin P.rightFields.length)) :
    Program (FieldedInput P) (FieldedInput P) (fieldedInputBits P) (fieldedInputBits P) := by
  let data := fieldedCanonicalRecordProgram P
  let graph := fieldedGraphProgram P
  let newGraph := (g.replacePlaneProgram drawing).comp graph
  let edgeCount := graphEdgeCountProgram.comp (PlaneInput.publicToNumericProgram.comp graph)
  let rows := (projectSecond publicInputBits MarkPairBits).comp data
  let leftRows := (projectFirst RowsBits RowsBits).comp rows
  let rightRows := (projectSecond RowsBits RowsBits).comp rows
  let newLeft := (appendMarkBlocksProgram (List.ofFn (fun i => (left i).map Fin.val))).comp
    (leftRows.fanout edgeCount)
  let newRight := (appendMarkBlocksProgram (List.ofFn (fun i => (right i).map Fin.val))).comp
    (rightRows.fanout edgeCount)
  let record : Program (FieldedInput P) (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits P) canonicalRecordBits :=
    newGraph.fanout (newLeft.fanout newRight)
  have hrecord (input : FieldedInput P) :
      record.run input = (g.replaceFieldedInput P drawing left right input).publicRecord := by
    have hgraph : newGraph.run input = g.replacePlaneInput drawing input.graph := by
      change (g.replacePlaneProgram drawing).run ((fieldedGraphProgram P).run input) = _
      rw [fieldedGraphProgram_run, replacePlaneProgram_run]
    have hcount : edgeCount.run input = input.graph.val.edges.length := by
      change ((fieldedGraphProgram P).run input).val.edges.length = _
      rw [fieldedGraphProgram_run]
    have hrows : rows.run input = input.publicRecord.2 := by
      change ((fieldedCanonicalRecordProgram P).run input).2 = _
      rw [fieldedCanonicalRecordProgram_run]
    rw [replaceFieldedInput_publicRecord]
    change (newGraph.run input,
      (appendMarkBlocksProgram (List.ofFn (fun i => (left i).map Fin.val))).run
        ((rows.run input).1, edgeCount.run input),
      (appendMarkBlocksProgram (List.ofFn (fun i => (right i).map Fin.val))).run
        ((rows.run input).2, edgeCount.run input)) = _
    rw [hgraph, hrows, hcount, appendMarkBlocksProgram_run, appendMarkBlocksProgram_run]
  let certified := (record.transport
    (fun input => (g.replaceFieldedInput P drawing left right input).publicRecord) hrecord)
      |>.certifyOutput (fun input =>
        (g.replaceFieldedInput P drawing left right input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- Running `g.replaceFieldedProgram` on `input` returns `g.replaceFieldedInput P drawing left
    right input`. -/
@[simp] theorem replaceFieldedProgram_run {l r : ℕ} (P : Presentation r l)
    (g : ShoreTyped G false true) (drawing : PlanarHom.TwoTerminal.StripDrawing G)
    (left : Fin (Fintype.card g.RowPrivate) → List (Fin P.leftFields.length))
    (right : Fin (Fintype.card g.ColumnPrivate) → List (Fin P.rightFields.length))
    (input : FieldedInput P) :
    (g.replaceFieldedProgram P drawing left right).run input =
      g.replaceFieldedInput P drawing left right input := by
  apply FieldedInput.publicRecord_injective P
  simp only [replaceFieldedProgram, Program.comp_run, certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end
end SymPlGH.TwoSorted.ShoreTyped
