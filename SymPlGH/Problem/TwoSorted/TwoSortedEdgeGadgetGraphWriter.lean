module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGadgetGraph
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Polynomial time writer for the fixed edge replacement

The input supplies each host edge frame. The writer enumerates those frames
and emits the fixed local roster with private vertex offsets. The unary
shore headers grow by a fixed multiple of the number of host frames.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.ShoreTyped

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

abbrev N_twoSortedEdgeGadgetGraphWriter := natBitEncoding
abbrev U_twoSortedEdgeGadgetGraphWriter := unaryNatBitEncoding
abbrev NN_twoSortedEdgeGadgetGraphWriter := prodBitEncoding N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter
abbrev LNN_twoSortedEdgeGadgetGraphWriter := listBitEncoding NN_twoSortedEdgeGadgetGraphWriter

abbrev GraphTuple := ℕ × (ℕ × List (ℕ × ℕ))
abbrev GraphTupleBits := prodBitEncoding U_twoSortedEdgeGadgetGraphWriter (prodBitEncoding U_twoSortedEdgeGadgetGraphWriter LNN_twoSortedEdgeGadgetGraphWriter)
abbrev TwoSortedEdgeGadgetGraphWriter.PortInput := ℕ × (ℕ × ℕ)
open TwoSortedEdgeGadgetGraphWriter
abbrev PortInputBits := prodBitEncoding N_twoSortedEdgeGadgetGraphWriter (prodBitEncoding N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter)
abbrev TwoSortedEdgeGadgetGraphWriter.EdgeInput := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))
abbrev EdgeInputBits := prodBitEncoding NN_twoSortedEdgeGadgetGraphWriter (prodBitEncoding N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter)

def resolveNumericPort {p : ℕ} (port : Option (Fin p)) (input : PortInput) : ℕ :=
  match port with
  | none => input.2.2
  | some i => input.1 + (input.2.1 * p + i.val)

def resolveNumericPortProgram {p : ℕ} (port : Option (Fin p)) :
    Program PortInput ℕ PortInputBits N_twoSortedEdgeGadgetGraphWriter := by
  let tail := projectSecond N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter
  match port with
  | none => exact (projectSecond N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp tail
  | some i =>
    let old := projectFirst N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter
    let owner := (projectFirst N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp tail
    let scaled := multiplication.comp (owner.fanout (constant PortInputBits N_twoSortedEdgeGadgetGraphWriter p))
    let offset := add.comp (scaled.fanout (constant PortInputBits N_twoSortedEdgeGadgetGraphWriter i.val))
    exact add.comp (old.fanout offset)

@[simp] theorem resolveNumericPortProgram_run {p : ℕ} (port : Option (Fin p))
    (input : PortInput) :
    (resolveNumericPortProgram port).run input = resolveNumericPort port input := by
  cases port <;> rfl

def resolveNumericEdge {p q : ℕ} (ends : Option (Fin p) × Option (Fin q))
    (input : EdgeInput) : ℕ × ℕ :=
  (resolveNumericPort ends.1 (input.1.1, input.2.1, input.2.2.1),
   resolveNumericPort ends.2 (input.1.2, input.2.1, input.2.2.2))

def resolveNumericEdgeProgram {p q : ℕ} (ends : Option (Fin p) × Option (Fin q)) :
    Program EdgeInput (ℕ × ℕ) EdgeInputBits NN_twoSortedEdgeGadgetGraphWriter := by
  let header := projectFirst NN_twoSortedEdgeGadgetGraphWriter (prodBitEncoding N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter)
  let frame := projectSecond NN_twoSortedEdgeGadgetGraphWriter (prodBitEncoding N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter)
  let owner := (projectFirst N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter).comp frame
  let oldEdge := (projectSecond N_twoSortedEdgeGadgetGraphWriter NN_twoSortedEdgeGadgetGraphWriter).comp frame
  let left := ((projectFirst N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp header).fanout
    (owner.fanout ((projectFirst N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp oldEdge))
  let right := ((projectSecond N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp header).fanout
    (owner.fanout ((projectSecond N_twoSortedEdgeGadgetGraphWriter N_twoSortedEdgeGadgetGraphWriter).comp oldEdge))
  exact ((resolveNumericPortProgram ends.1).comp left).fanout
    ((resolveNumericPortProgram ends.2).comp right)

@[simp] theorem resolveNumericEdgeProgram_run {p q : ℕ}
    (ends : Option (Fin p) × Option (Fin q)) (input : EdgeInput) :
    (resolveNumericEdgeProgram ends).run input = resolveNumericEdge ends input := by
  simp [resolveNumericEdgeProgram, resolveNumericEdge]

def replaceOneEdgeProgram {p q : ℕ} :
    (roster : List (Option (Fin p) × Option (Fin q))) →
      Program EdgeInput (List (ℕ × ℕ)) EdgeInputBits LNN_twoSortedEdgeGadgetGraphWriter
  | [] => constant EdgeInputBits LNN_twoSortedEdgeGadgetGraphWriter []
  | ends :: rest =>
    (consFramedList NN_twoSortedEdgeGadgetGraphWriter).comp
      ((resolveNumericEdgeProgram ends).fanout (replaceOneEdgeProgram rest))

@[simp] theorem replaceOneEdgeProgram_run {p q : ℕ}
    (roster : List (Option (Fin p) × Option (Fin q))) (input : EdgeInput) :
    (replaceOneEdgeProgram roster).run input =
      roster.map (fun ends => resolveNumericEdge ends input) := by
  induction roster with
  | nil => rfl
  | cons ends rest ih => simp [replaceOneEdgeProgram, ih]

def replaceGraphTuple {p q : ℕ}
    (roster : List (Option (Fin p) × Option (Fin q))) (input : GraphTuple) : GraphTuple :=
  (input.1 + input.2.2.length * p,
   input.2.1 + input.2.2.length * q,
   ((input.2.2.mapIdx fun i e => (i, e)).map fun frame =>
     roster.map fun ends => resolveNumericEdge ends ((input.1, input.2.1), frame)).flatten)

def replaceGraphTupleProgram {p q : ℕ}
    (roster : List (Option (Fin p) × Option (Fin q))) :
    Program GraphTuple GraphTuple GraphTupleBits GraphTupleBits := by
  let left := projectFirst U_twoSortedEdgeGadgetGraphWriter (prodBitEncoding U_twoSortedEdgeGadgetGraphWriter LNN_twoSortedEdgeGadgetGraphWriter)
  let tail := projectSecond U_twoSortedEdgeGadgetGraphWriter (prodBitEncoding U_twoSortedEdgeGadgetGraphWriter LNN_twoSortedEdgeGadgetGraphWriter)
  let right := (projectFirst U_twoSortedEdgeGadgetGraphWriter LNN_twoSortedEdgeGadgetGraphWriter).comp tail
  let graphEdges := (projectSecond U_twoSortedEdgeGadgetGraphWriter LNN_twoSortedEdgeGadgetGraphWriter).comp tail
  let count := (framedListLengthUnary NN_twoSortedEdgeGadgetGraphWriter).comp graphEdges
  let leftNew := mulUnary.comp (count.fanout (constant GraphTupleBits U_twoSortedEdgeGadgetGraphWriter p))
  let rightNew := mulUnary.comp (count.fanout (constant GraphTupleBits U_twoSortedEdgeGadgetGraphWriter q))
  let leftCount := addUnary.comp (left.fanout leftNew)
  let rightCount := addUnary.comp (right.fanout rightNew)
  let headers := (unaryToBinary.comp left).fanout (unaryToBinary.comp right)
  let frames := (enumerateFramedList NN_twoSortedEdgeGadgetGraphWriter).comp graphEdges
  let chunks := (retainedWordRow (replaceOneEdgeProgram roster)).comp (headers.fanout frames)
  let allEdges := (flattenFramedList NN_twoSortedEdgeGadgetGraphWriter).comp chunks
  exact (leftCount.fanout (rightCount.fanout allEdges)).transport
    (replaceGraphTuple roster)
    (by intro input
        simp [leftCount, rightCount, allEdges, chunks, leftNew, rightNew, count,
          headers, frames, graphEdges, left, right, tail, replaceGraphTuple])

variable {I E : Type} {G : PlanarHom.TwoTerminal I E} [Fintype I] [Fintype E]

def roster (g : ShoreTyped G false true) :
    List (Option (Fin (Fintype.card g.RowPrivate)) ×
      Option (Fin (Fintype.card g.ColumnPrivate))) :=
  List.ofFn fun i => g.edgePorts ((Fintype.equivFin E).symm i)

private theorem resolveNumericPort_eq {p n m : ℕ} (port : Option (Fin p))
    (v : Fin n) (e : Fin m) :
    resolveNumericPort port (n, e.val, v.val) = (resolveEdgePort v e port).val := by
  cases port <;>
    simp [resolveNumericPort, resolveEdgePort, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

private theorem replaceGraphTuple_eq (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :
    replaceGraphTuple g.roster (host.leftVertices, host.rightVertices, host.edges) =
      ((g.replaceGraphCode host h).leftVertices,
       (g.replaceGraphCode host h).rightVertices, (g.replaceGraphCode host h).edges) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [replaceGraphCode, replaceGraphTuple, List.mapIdx_eq_ofFn, List.map_ofFn]
  conv_rhs => rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext e
  simp only [roster, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext f
  have hlt : e.val * Fintype.card E + f.val < host.edges.length * Fintype.card E := by
    calc
      _ < (e.val + 1) * Fintype.card E := by simp [Nat.add_mul, f.isLt]
      _ ≤ _ := Nat.mul_le_mul_right _ e.isLt
  have hindex : (⟨e.val * Fintype.card E + f.val, hlt⟩ :
      Fin (host.edges.length * Fintype.card E)) = finProdFinEquiv (e, f) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hindex, Equiv.symm_apply_apply]
  dsimp only [resolveNumericEdge, replacementEdge]
  apply Prod.ext
  · exact resolveNumericPort_eq _ (⟨(host.edges.get e).1, (h e).1⟩ : Fin host.leftVertices) e
  · exact resolveNumericPort_eq _ (⟨(host.edges.get e).2, (h e).2⟩ : Fin host.rightVertices) e

def numericReplacement (g : ShoreTyped G false true) (host : GraphCode) :
    GraphCode :=
  let out := replaceGraphTuple g.roster (host.leftVertices, host.rightVertices, host.edges)
  ⟨out.1, out.2.1, out.2.2⟩

theorem numericReplacement_eq (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :
    g.numericReplacement host = g.replaceGraphCode host h := by
  unfold numericReplacement
  rw [replaceGraphTuple_eq g host h]

def numericReplacementProgram (g : ShoreTyped G false true) :
    Program GraphCode GraphCode graphNumericEncoding graphNumericEncoding :=
  Program.ofPolytime _ _ g.numericReplacement (by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun host : GraphCode =>
        (host.leftVertices, host.rightVertices, host.edges))
      (function := g.numericReplacement) (raw := (replaceGraphTupleProgram g.roster).polytime)
    · intro host
      rfl
    · intro host
      rfl)

/-- The source word pays for the entire public plane replacement record. -/
def replacePlaneProgram (g : ShoreTyped G false true)
    (drawing : PlanarHom.TwoTerminal.StripDrawing G) :
    Program PlaneInput PlaneInput publicInputBits publicInputBits := by
  let raw := GraphCode.numericToPublicProgram.comp
    (g.numericReplacementProgram.comp PlaneInput.publicToNumericProgram)
  exact Program.ofPolytime _ _ (g.replacePlaneInput drawing) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := g.replacePlaneInput drawing) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      dsimp only [id]
      have heq : raw.run input = (g.replacePlaneInput drawing input).val := by
        change g.numericReplacement input.val = _
        exact numericReplacement_eq g input.val (Classical.choose input.property)
      rw [heq]
      rfl)

/-- The replacement program computes the plane input with the gadget substituted. -/
@[simp] theorem replacePlaneProgram_run (g : ShoreTyped G false true)
    (drawing : PlanarHom.TwoTerminal.StripDrawing G) (host : PlaneInput) :
    (g.replacePlaneProgram drawing).run host = g.replacePlaneInput drawing host := rfl

end
end SymPlGH.TwoSorted.ShoreTyped
