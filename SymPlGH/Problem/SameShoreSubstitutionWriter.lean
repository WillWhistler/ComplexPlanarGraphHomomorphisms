module

public import SymPlGH.Problem.SameShoreSubstitutionGraph
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGadgetFieldedWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedEmptyFieldWriter
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram

/-!
# Costed writing of same-shore gadget queries

The source word pays for the old vertices and each physical edge
occurrence. The local edge roster and private mark rows are fixed.
Their original palette labels are copied into the official record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarHom (TwoTerminal)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

abbrev N_sameShoreSubstitutionWriter := natBitEncoding
abbrev U_sameShoreSubstitutionWriter := unaryNatBitEncoding
abbrev NN_sameShoreSubstitutionWriter := prodBitEncoding N_sameShoreSubstitutionWriter N_sameShoreSubstitutionWriter
abbrev LNN_sameShoreSubstitutionWriter := listBitEncoding NN_sameShoreSubstitutionWriter
abbrev C_sameShoreSubstitutionWriter := RawConstraint.bitEncoding
abbrev CL_sameShoreSubstitutionWriter := listBitEncoding C_sameShoreSubstitutionWriter
abbrev Fields_sameShoreSubstitutionWriter := prodBitEncoding U_sameShoreSubstitutionWriter CL_sameShoreSubstitutionWriter
abbrev SameShoreSubstitutionWriter.Frame := ℕ × (ℕ × RawConstraint)
open SameShoreSubstitutionWriter
abbrev SameShoreSubstitutionWriter.FrameBits := prodBitEncoding N_sameShoreSubstitutionWriter (prodBitEncoding N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter)

def indexedBlock (width localIndex : ℕ) : Program Frame ℕ FrameBits N_sameShoreSubstitutionWriter := by
  let edgeIndex := (projectFirst N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter).comp (projectSecond N_sameShoreSubstitutionWriter (prodBitEncoding N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter))
  let offset := multiplication.comp (edgeIndex.fanout (constant FrameBits N_sameShoreSubstitutionWriter width))
  exact add.comp (offset.fanout (constant FrameBits N_sameShoreSubstitutionWriter localIndex))

def numericEdge (p q : ℕ) (ports : Fin p × (Bool ⊕ Fin q))
    (frame : Frame) : ℕ × ℕ :=
  (frame.2.1 * p + ports.1.val,
    match ports.2 with
    | .inl b => frame.2.2.scope[b.toNat]?.getD 0
    | .inr i => frame.1 + (frame.2.1 * q + i.val))

def numericEdgeProgram {p q : ℕ} (ports : Fin p × (Bool ⊕ Fin q)) :
    Program Frame (ℕ × ℕ) FrameBits NN_sameShoreSubstitutionWriter := by
  let left := indexedBlock p ports.1.val
  let right : Program Frame ℕ FrameBits N_sameShoreSubstitutionWriter :=
    match ports.2 with
    | .inl b => (rawEndpointProgram b.toNat).comp
        ((projectSecond N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter).comp (projectSecond N_sameShoreSubstitutionWriter (prodBitEncoding N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter)))
    | .inr i => add.comp ((projectFirst N_sameShoreSubstitutionWriter (prodBitEncoding N_sameShoreSubstitutionWriter C_sameShoreSubstitutionWriter)).fanout (indexedBlock q i.val))
  exact left.fanout right

@[simp] theorem numericEdgeProgram_run {p q : ℕ}
    (ports : Fin p × (Bool ⊕ Fin q)) (frame : Frame) :
    (numericEdgeProgram ports).run frame = numericEdge p q ports frame := by
  rcases ports with ⟨row, b | column⟩ <;>
    simp [numericEdgeProgram, indexedBlock, numericEdge]

def numericChunkProgram {p q : ℕ} :
    (roster : List (Fin p × (Bool ⊕ Fin q))) → Program Frame (List (ℕ × ℕ)) FrameBits LNN_sameShoreSubstitutionWriter
  | [] => constant FrameBits LNN_sameShoreSubstitutionWriter []
  | ports :: rest =>
    (consFramedList NN_sameShoreSubstitutionWriter).comp ((numericEdgeProgram ports).fanout (numericChunkProgram rest))

@[simp] theorem numericChunkProgram_run {p q : ℕ}
    (roster : List (Fin p × (Bool ⊕ Fin q))) (frame : Frame) :
    (numericChunkProgram roster).run frame = roster.map (fun ports => numericEdge p q ports frame) := by
  induction roster with
  | nil => rfl
  | cons ends rest ih => simp [numericChunkProgram, ih]

def SameShoreSubstitutionWriter.fieldsProgram {p q : ℕ} (roster : List (Fin p × (Bool ⊕ Fin q))) :
    Program (ℕ × List RawConstraint) (ℕ × (ℕ × List (ℕ × ℕ)))
      Fields_sameShoreSubstitutionWriter (prodBitEncoding U_sameShoreSubstitutionWriter (prodBitEncoding U_sameShoreSubstitutionWriter LNN_sameShoreSubstitutionWriter)) := by
  let vertices := projectFirst U_sameShoreSubstitutionWriter CL_sameShoreSubstitutionWriter
  let rows := projectSecond U_sameShoreSubstitutionWriter CL_sameShoreSubstitutionWriter
  let count := (framedListLengthUnary C_sameShoreSubstitutionWriter).comp rows
  let leftCount := mulUnary.comp (count.fanout (constant Fields_sameShoreSubstitutionWriter U_sameShoreSubstitutionWriter p))
  let colCount := mulUnary.comp (count.fanout (constant Fields_sameShoreSubstitutionWriter U_sameShoreSubstitutionWriter q))
  let rightCount := addUnary.comp (vertices.fanout colCount)
  let frames := (enumerateFramedList C_sameShoreSubstitutionWriter).comp rows
  let chunks := (retainedWordRow (numericChunkProgram roster)).comp
    ((unaryToBinary.comp vertices).fanout frames)
  exact leftCount.fanout (rightCount.fanout ((flattenFramedList NN_sameShoreSubstitutionWriter).comp chunks))

@[simp] theorem SameShoreSubstitutionWriter.fieldsProgram_run {p q : ℕ} (roster : List (Fin p × (Bool ⊕ Fin q)))
    (n : ℕ) (rows : List RawConstraint) :
    (fieldsProgram roster).run (n, rows) =
      (rows.length * p, (n + rows.length * q,
        ((rows.mapIdx fun e row => (e, row)).map fun frame =>
          roster.map fun ports => numericEdge p q ports (n, frame)).flatten)) := by
  simp [fieldsProgram]

variable {I E : Type} {G : TwoTerminal I E} [Fintype I] [Fintype E]

def numericRoster (g : ShoreTyped G false false) :
    List (Fin (Fintype.card g.PrivateRow) × (Bool ⊕ Fin (Fintype.card g.PrivateColumn))) :=
  List.ofFn fun f : Fin (Fintype.card E) =>
    let ports := g.sameShorePorts ((Fintype.equivFin E).symm f)
    (Fintype.equivFin g.PrivateRow ports.1,
      Sum.map id (Fintype.equivFin g.PrivateColumn) ports.2)

private theorem scope_getD_endpoint (source : Code)
    (e : Fin source.val.constraints.length) (b : Bool) :
    ((source.val.constraints.get e).scope[b.toNat]?).getD 0 =
      (if b then source.toPlanarHomMultiGraph.dst e else source.toPlanarHomMultiGraph.src e).val := by
  have hget : source.val.constraints.get e = source.val.constraintAt e := rfl
  rw [hget, source.val.constraintAt_scope_eq_ofFn_variableAt source.prop e]
  cases b <;> simp [Code.toPlanarHomMultiGraph, binaryFamily, List.ofFn_succ]

omit [Fintype E] in
private theorem numeric_roster_eq (g : ShoreTyped G false false)
    (source : Code) (e : Fin source.val.constraints.length) (f : E) :
    numericEdge (Fintype.card g.PrivateRow) (Fintype.card g.PrivateColumn)
        (Fintype.equivFin g.PrivateRow (g.sameShorePorts f).1,
          Sum.map id (Fintype.equivFin g.PrivateColumn) (g.sameShorePorts f).2)
        (source.val.variableCount, e.val, source.val.constraints.get e) =
      ((g.sameShoreEnds source e f).1.val, (g.sameShoreEnds source e f).2.val) := by
  unfold numericEdge sameShoreEnds
  obtain ⟨row, col⟩ := g.sameShorePorts f
  refine Prod.ext ?_ ?_
  · simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  · rcases col with (b | i)
    · cases b
      · exact scope_getD_endpoint source e false
      · exact scope_getD_endpoint source e true
    · simp [sameShoreResolveColumn, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem fieldsProgram_eq (g : ShoreTyped G false false) (source : Code) :
    (fieldsProgram g.numericRoster).run (source.val.variableCount, source.val.constraints) =
      let target := g.sameShoreGraphCode source
      (target.leftVertices, (target.rightVertices, target.edges)) := by
  rw [fieldsProgram_run]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change _ = List.ofFn (fun i : Fin (source.val.constraints.length * Fintype.card E) =>
    let p := finProdFinEquiv.symm i
    let ends := g.sameShoreEnds source p.1 ((Fintype.equivFin E).symm p.2)
    (ends.1.val, ends.2.val))
  rw [List.ofFn_mul, List.mapIdx_eq_ofFn, List.map_ofFn]
  apply congrArg List.flatten
  rw [List.ofFn_inj]
  funext e
  simp only [Function.comp_apply]
  rw [numericRoster, List.map_ofFn, List.ofFn_inj]
  funext f
  have hindex : (⟨e.val * Fintype.card E + f.val, by
    calc
      _ < (e.val + 1) * Fintype.card E := by simp [Nat.add_mul, f.isLt]
      _ ≤ _ := Nat.mul_le_mul_right _ e.isLt⟩ :
      Fin (source.val.constraints.length * Fintype.card E)) = finProdFinEquiv (e, f) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [Function.comp_apply, hindex, Equiv.symm_apply_apply]
  exact g.numeric_roster_eq source e ((Fintype.equivFin E).symm f)

abbrev sourceBits_sameShoreSubstitutionWriter :=
  SymPlGH.BitEncoding.restrict bitEncoding (fun source : Code => source.toPlanarHomMultiGraph.Planar)

def graphNumericProgram (g : ShoreTyped G false false) :
    Program Code GraphCode bitEncoding graphNumericEncoding := by
  let fields := (fieldsProgram g.numericRoster).comp rawIndependentSetSourceFieldsProgram
  exact Program.ofPolytime _ _ (g.sameShoreGraphCode) (by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val) (function := g.sameShoreGraphCode) (raw := fields.polytime)
    · intro _
      rfl
    · intro source
      rw [show fields.run source.val =
        (fieldsProgram g.numericRoster).run (source.val.variableCount, source.val.constraints) by rfl]
      rw [g.fieldsProgram_eq source]
      rfl)

/-- The fixed-roster writer produces the official two-shore plane word. -/
def sameShorePlaneProgram (g : ShoreTyped G false false)
    (drawing : TwoTerminal.PlanarEdgeGadget G) :
    Program GramPlaneCode PlaneInput sourceBits_sameShoreSubstitutionWriter publicInputBits := by
  let raw := GraphCode.numericToPublicProgram.comp
    (g.graphNumericProgram.restrictInput
      (predicate := fun source : Code => source.toPlanarHomMultiGraph.Planar))
  exact Program.ofPolytime _ _ (g.sameShorePlaneInput drawing) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := g.sameShorePlaneInput drawing) (raw := raw.polytime)
    · intro source
      rfl
    · intro source
      rfl)

/-- Running `g.sameShorePlaneProgram` on `source` returns `g.sameShorePlaneInput drawing source`. -/
@[simp] theorem sameShorePlaneProgram_run (g : ShoreTyped G false false)
    (drawing : TwoTerminal.PlanarEdgeGadget G) (source : GramPlaneCode) :
    (g.sameShorePlaneProgram drawing).run source = g.sameShorePlaneInput drawing source := rfl

/-- The new vertices keep all literal private marks. The old vertices
carry the empty column word. -/
def sameShoreFieldedInput {q r : ℕ} (P : Presentation r q)
    (g : ShoreTyped G false false) (drawing : TwoTerminal.PlanarEdgeGadget G)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (source : GramPlaneCode) : FieldedInput P where
  graph := g.sameShorePlaneInput drawing source
  leftMarks v := left ((Fintype.equivFin g.PrivateRow).symm (finProdFinEquiv.symm v).2).val
  rightMarks := appendPrivateRows (fun _ => [])
    (fun i => right ((Fintype.equivFin g.PrivateColumn).symm i).val)

private theorem privateRows_eq {V : Type} {m p : ℕ} (row : Fin p → V) :
    List.ofFn (fun i : Fin (m * p) => row (finProdFinEquiv.symm i).2) =
      (List.replicate m (List.ofFn row)).flatten := by
  rw [List.ofFn_mul, ← List.ofFn_const (n := m)]
  apply congrArg List.flatten
  rw [List.ofFn_inj]
  funext e
  rw [List.ofFn_inj]
  funext i
  have hindex : (⟨e.val * p + i.val, by
    calc
      _ < (e.val + 1) * p := by simp [Nat.add_mul, i.isLt]
      _ ≤ _ := Nat.mul_le_mul_right _ e.isLt⟩ : Fin (m * p)) =
      finProdFinEquiv (e, i) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hindex, Equiv.symm_apply_apply]

theorem sameShore_publicRecord {q r : ℕ} (P : Presentation r q)
    (g : ShoreTyped G false false) (drawing : TwoTerminal.PlanarEdgeGadget G)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (source : GramPlaneCode) :
    (g.sameShoreFieldedInput P drawing left right source).publicRecord =
      (g.sameShorePlaneInput drawing source,
        (List.replicate source.val.val.constraints.length
          (List.ofFn fun i => (left ((Fintype.equivFin g.PrivateRow).symm i).val).map Fin.val)).flatten,
        List.replicate source.val.val.variableCount [] ++
          (List.replicate source.val.val.constraints.length
            (List.ofFn fun i => (right ((Fintype.equivFin g.PrivateColumn).symm i).val).map Fin.val)).flatten) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change List.ofFn (fun i : Fin (source.val.val.constraints.length * Fintype.card g.PrivateRow) =>
      (left ((Fintype.equivFin g.PrivateRow).symm (finProdFinEquiv.symm i).2).val).map Fin.val) = _
    exact privateRows_eq (m := source.val.val.constraints.length)
      (fun i : Fin (Fintype.card g.PrivateRow) =>
        (left ((Fintype.equivFin g.PrivateRow).symm i).val).map Fin.val)
  · let forget : List (Fin P.rightFields.length) → List ℕ := List.map Fin.val
    change List.ofFn (forget ∘ appendPrivateRows (m := source.val.val.constraints.length)
      (fun _ : Fin source.val.val.variableCount => [])
      (fun j => right ((Fintype.equivFin g.PrivateColumn).symm j).val)) = _
    rw [← List.map_ofFn, appendPrivateRows, List.ofFn_fin_append, List.map_append]
    change _ = List.replicate _ [] ++ _
    congr 1
    · simp [forget]
    · rw [List.map_ofFn]
      exact privateRows_eq (m := source.val.val.constraints.length)
        (fun i : Fin (Fintype.card g.PrivateColumn) =>
          (right ((Fintype.equivFin g.PrivateColumn).symm i).val).map Fin.val)

abbrev SameShoreSubstitutionWriter.RowBits := listBitEncoding N_sameShoreSubstitutionWriter
abbrev SameShoreSubstitutionWriter.RowsBits := listBitEncoding RowBits

/-- The source pays for one left and one right private mark block per
edge. The original vertices receive empty mark words. -/
def sameShoreFieldedProgram {q r : ℕ} (P : Presentation r q)
    (g : ShoreTyped G false false) (drawing : TwoTerminal.PlanarEdgeGadget G)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length)) :
    Program GramPlaneCode (FieldedInput P) sourceBits_sameShoreSubstitutionWriter (fieldedInputBits P) := by
  let fields : Program GramPlaneCode (ℕ × List RawConstraint) sourceBits_sameShoreSubstitutionWriter Fields_sameShoreSubstitutionWriter :=
    Program.ofPolytime _ _ (fun source => source.val.val.serialise) (by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun source : GramPlaneCode => source.val.val)
        (function := fun source : GramPlaneCode => source.val.val.serialise)
        (raw := rawIndependentSetSourceFieldsProgram.polytime)
      · intro _
        rfl
      · intro _
        rfl)
  let vertices := (projectFirst U_sameShoreSubstitutionWriter CL_sameShoreSubstitutionWriter).comp fields
  let edges := (projectSecond U_sameShoreSubstitutionWriter CL_sameShoreSubstitutionWriter).comp fields
  let count := (framedListLengthUnary C_sameShoreSubstitutionWriter).comp edges
  let old := emptyMarkRowsProgram.comp vertices
  let leftBlock : MarkRows := List.ofFn fun i =>
    (left ((Fintype.equivFin g.PrivateRow).symm i).val).map Fin.val
  let rightBlock : MarkRows := List.ofFn fun i =>
    (right ((Fintype.equivFin g.PrivateColumn).symm i).val).map Fin.val
  let repeatBlock (block : MarkRows) :=
    (repeatFramedListByUnary RowBits).comp ((constant sourceBits_sameShoreSubstitutionWriter RowsBits block).fanout count)
  let rightRows := (appendFramedList RowBits).comp (old.fanout (repeatBlock rightBlock))
  let data := (g.sameShorePlaneProgram drawing).fanout ((repeatBlock leftBlock).fanout rightRows)
  have hdata (source : GramPlaneCode) :
      data.run source = (g.sameShoreFieldedInput P drawing left right source).publicRecord := by
    simp [data, rightRows, old, repeatBlock, count, edges, vertices, fields, RawInstance.serialise,
      leftBlock, rightBlock, sameShore_publicRecord]
  let certified := (data.transport
    (fun source => (g.sameShoreFieldedInput P drawing left right source).publicRecord) hdata).certifyOutput
    (predicate := FieldedRecordValid P)
    (fun source => (g.sameShoreFieldedInput P drawing left right source).publicRecord_valid)
  let program := (certifiedRecordToFieldedProgram P).comp certified
  exact program.transport (g.sameShoreFieldedInput P drawing left right) (by
    intro source
    apply FieldedInput.publicRecord_injective P
    change (CertifiedFieldedRecord.toFieldedInput (P := P) (certified.run source)).publicRecord = _
    rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
    rfl)

/-- The same-shore fielded program computes the same-shore fielded input. -/
@[simp] theorem sameShoreFieldedProgram_run {q r : ℕ} (P : Presentation r q)
    (g : ShoreTyped G false false) (drawing : TwoTerminal.PlanarEdgeGadget G)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (source : GramPlaneCode) :
    (g.sameShoreFieldedProgram P drawing left right).run source =
      g.sameShoreFieldedInput P drawing left right source := rfl

end SymPlGH.TwoSorted.ShoreTyped
