module

public import SymPlGH.Problem.Native.NativeColumnProbeLanguage
public import SymPlGH.Problem.Bipartite.BipartiteRankIndex
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse

/-!
# Numbering an anchored forward block

Every vertex incident to a directed edge has its shore determined by
the ordered endpoint columns. Sort both shores in vertex order, then
retain the index of every occurrence in the edge list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarCounting.Statement (PlaneGraphInput)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured
open scoped Classical

/-- An original forward-block query with a declared degree guard and
one ordinary-edge anchor at every vertex. -/
def NativeBareValid (permitted : Bool → ℕ → Prop) (g : MixedCode) : Prop :=
  g.PlanarValid 1 0 ∧ Nonempty (ColumnWord permitted g)

def sourceVertices (g : MixedCode) : List ℕ := g.edges.map Prod.fst

/-- The printed left shore is the column shore. The vertices
occurring as sources are on the right shore. -/
def printedSide (g : MixedCode) (v : ℕ) : Bool := decide (v ∈ sourceVertices g)

/-- At every vertex of a valid column code, the printed side is the complement of the shore given
    by the column word. -/
theorem printedSide_compl {permitted : Bool → ℕ → Prop} {g : MixedCode}
    (valid : g.Valid 1 0) (word : ColumnWord permitted g) (v : ℕ) (bound : v < g.vertices) :
    printedSide g v = !word.shore v := by
  rcases h : word.shore v with _ | _
  · obtain ⟨e, he, zero, src | dst⟩ := word.covered v bound
    · exact decide_eq_true (List.mem_map.mpr ⟨e, he, src⟩)
    · have typed := word.typed e he
      rw [EdgeTyped, ite_eq_left zero, dst, h] at typed
      exact Bool.noConfusion typed.2
  · have absent : v ∉ sourceVertices g := by
      intro found
      obtain ⟨e, he, src⟩ := List.mem_map.mp found
      have zero : e.2.2 = 0 := by have := (valid.1 e he).2.2; omega
      have typed := word.typed e he
      rw [EdgeTyped, ite_eq_left zero, src, h] at typed
      exact Bool.noConfusion typed.1
    simp [printedSide, absent]

/-- The physical input of a valid native code. -/
def physicalInput {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (h : NativeBareValid permitted g) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomMixedInput ⟨g, h.1⟩

/-- The physical input of a bare valid code has as many edges as the code. -/
theorem physicalInput_edgeLength {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (h : NativeBareValid permitted g) : (physicalInput h).val.edges.length = g.edges.length := by
  simp [physicalInput, PlaneGraphInput.ofPlanarHomMixedInput,
    PlaneGraphInput.ofPlanarHomPlanarValid, MixedCode.underlying,
    PlanarCounting.Statement.GraphCode.ofPlanarHomCode]

/-- Each edge of the physical input has the endpoints of the corresponding edge of the code. -/
theorem physicalInput_edgeRead {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (h : NativeBareValid permitted g) (e : Fin (physicalInput h).val.edges.length) :
    let p := Fin.cast (physicalInput_edgeLength h) e
    (physicalInput h).val.edges.get e = ((g.edges.get p).1, (g.edges.get p).2.1) := by
  let f : RawEdge → ℕ × ℕ := fun e => (e.1, e.2.1)
  have bound : e.val < (g.edges.map f).length := by
    rw [List.length_map, ← physicalInput_edgeLength h]
    exact e.isLt
  change (g.edges.map f)[e.val]'bound =
    ((g.edges.get (Fin.cast (physicalInput_edgeLength h) e)).1,
      (g.edges.get (Fin.cast (physicalInput_edgeLength h) e)).2.1)
  rw [List.getElem_map]
  rfl

/-- Every edge of the physical input runs from a vertex with printed side true to a vertex with
    printed side false. -/
theorem physicalSide_edge {permitted : Bool → ℕ → Prop} {g : MixedCode}
    (h : NativeBareValid permitted g) (e : Fin (physicalInput h).val.edges.length) :
    printedSide g ((physicalInput h).val.edges.get e).1 = true ∧
      printedSide g ((physicalInput h).val.edges.get e).2 = false := by
  let p := Fin.cast (physicalInput_edgeLength h) e
  have reads : (physicalInput h).val.edges.get e =
      ((g.edges.get p).1, (g.edges.get p).2.1) := physicalInput_edgeRead h e
  have mem := List.get_mem g.edges p
  have valid := h.1.1.1 _ mem
  let word := Classical.choice h.2
  have zero : (g.edges.get p).2.2 = 0 := by omega
  have typed := word.typed _ mem
  rw [EdgeTyped, ite_eq_left zero] at typed
  rw [reads, printedSide_compl h.1.1 word _ valid.1,
    printedSide_compl h.1.1 word _ valid.2.1, typed.1, typed.2]
  decide

/-- The printed side is a proper side assignment of the physical input. -/
theorem printedSide_proper {permitted : Bool → ℕ → Prop} {g : MixedCode}
    (h : NativeBareValid permitted g) :
    IsProperSide (physicalInput h) (fun v => printedSide g v.val) := by
  intro edge
  change printedSide g ((physicalInput h).val.edges.get edge).1 ≠
    printedSide g ((physicalInput h).val.edges.get edge).2
  have read := physicalSide_edge h edge
  rw [read.1, read.2]
  decide

/-- The certified sorted graph of the printed code. -/
def nativeBarePlaneInput {permitted : Bool → ℕ → Prop}
    (input : {g : MixedCode // NativeBareValid permitted g}) : PlaneInput :=
  numberedPlaneInput (physicalInput input.property)
    (fun v => printedSide input.val v.val) (printedSide_proper input.property)

def NativeColumnBlockWriter.shoreVertices (g : MixedCode) (s : Bool) : List ℕ :=
  (List.range g.vertices).filter (fun v => printedSide g v == s)
open NativeColumnBlockWriter

def NativeColumnBlockWriter.reindexEdge (shores : List ℕ × List ℕ) (e : RawEdge) : ℕ × ℕ :=
  (shores.1.idxOf e.2.1, shores.2.idxOf e.1)

def nativeBareNumericCode (g : MixedCode) : GraphCode where
  leftVertices := (shoreVertices g false).length
  rightVertices := (shoreVertices g true).length
  edges := g.edges.map (reindexEdge (shoreVertices g false, shoreVertices g true))

private abbrev N := BitEncoding.nat
private abbrev U := BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding
private abbrev NN := N.prod N
private abbrev Edge := N.prod NN
private abbrev Shores := N.list.prod N.list
private abbrev LocalEdge := PlanarHom.LocalProductRecode.localProductEncoding N N
private abbrev LocalEdges := PlanarHom.LocalListRecode.localListEncoding LocalEdge
private abbrev LocalTail := PlanarHom.LocalProductRecode.localProductEncoding U LocalEdges

private theorem fp_sourceVertices : FP encoding N.list sourceVertices :=
  fp_edges.comp (PlanarHom.ListMapMachines.fp_map Edge N Prod.fst (fp_fst N NN))

private theorem fp_shoreVertices (s : Bool) : FP encoding N.list (fun g => shoreVertices g s) := by
  let C := N.list.prod N
  have member : FP C BitEncoding.bool (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) :=
    ((fp_snd N.list N).pair (fp_fst N.list N)).comp PlanarHom.GraphComponentMachines.fp_mem
  have filter : FP C BitEncoding.bool (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1) == s) :=
    member.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool (fun b => b == s))
  exact (fp_sourceVertices.pair (fp_vertices.comp PlanarHom.UnaryArithmeticMachines.fp_range)).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext _ _
      (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1) == s) filter)

private theorem fp_reindexEdge :
    FP (Shores.prod Edge) NN (fun p => reindexEdge p.1 p.2) := by
  let sides := fp_fst Shores Edge
  let occ := fp_snd Shores Edge
  let u := occ.comp (fp_fst N NN)
  let v := (occ.comp (fp_snd N NN)).comp (fp_fst N N)
  let columns := sides.comp (fp_fst N.list N.list)
  let rows := sides.comp (fp_snd N.list N.list)
  exact ((v.pair columns).comp PlanarHom.GraphComponentMachines.fp_index).pair
    ((u.pair rows).comp PlanarHom.GraphComponentMachines.fp_index)

theorem fp_nativeBareNumericCode :
    FP encoding (BitEncoding.ofLocal graphNumericEncoding) nativeBareNumericCode := by
  have count (s : Bool) : FP encoding U (fun g => (shoreVertices g s).length) :=
    ((fp_shoreVertices s).comp (PlanarHom.ListUnaryLengthMachine.fp_length N)).comp
      PlanarHom.LocalUnaryRecode.fp_recode
  have edges := (((fp_shoreVertices false).pair (fp_shoreVertices true)).pair fp_edges).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext Shores Edge NN
      (fun p => reindexEdge p.1 p.2) fp_reindexEdge)
  have recode : FP NN LocalEdge id := PlanarHom.LocalProductRecode.fp_recode N N
  have localEdges : FP encoding LocalEdges
      (fun g => g.edges.map (reindexEdge (shoreVertices g false, shoreVertices g true))) := by
    have h := (edges.comp (PlanarHom.ListMapMachines.fp_map NN LocalEdge id recode)).comp
      (PlanarHom.LocalListRecode.fp_recode LocalEdge)
    exact h.congr (fun _ => by simp)
  let tail := ((count true).pair localEdges).comp
    (PlanarHom.LocalProductRecode.fp_recode U LocalEdges)
  let record := ((count false).pair tail).comp (PlanarHom.LocalProductRecode.fp_recode U LocalTail)
  exact record.transportOutput (g := nativeBareNumericCode) (fun _ => rfl)

private theorem shoreVertices_false {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (h : NativeBareValid permitted g) :
    shoreVertices g false =
      ((leftVertexSet (physicalInput h) (fun v => printedSide g v.val)).sort (· ≤ ·)).map Fin.val := by
  unfold shoreVertices
  rw [SymPlGH.GHStatement.range_filter_eq_finset_sort_map]
  simp [leftVertexSet, Bool.beq_eq_decide_eq]
  rfl

private theorem shoreVertices_true {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (h : NativeBareValid permitted g) :
    shoreVertices g true =
      (((leftVertexSet (physicalInput h) (fun v => printedSide g v.val))ᶜ).sort (· ≤ ·)).map Fin.val := by
  unfold shoreVertices
  rw [SymPlGH.GHStatement.range_filter_eq_finset_sort_map]
  congr 2
  ext v
  simp [leftVertexSet, Bool.beq_eq_decide_eq, Finset.mem_filter]
  change _ ↔ v ∈ Finset.univ.filter (fun w : Fin g.vertices => printedSide g w.val = true)
  simp
  exact fun _ => Finset.mem_univ _

theorem nativeBareNumericCode_eq {permitted : Bool → ℕ → Prop}
    (input : {g : MixedCode // NativeBareValid permitted g}) :
    nativeBareNumericCode input.val = (nativeBarePlaneInput input).val := by
  let g := input.val
  let p := physicalInput input.property
  let side : Fin p.val.vertices → Bool := fun v => printedSide g v.val
  change nativeBareNumericCode g = numberedCode p side
  rw [nativeBareNumericCode, numberedCode, GraphCode.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [shoreVertices_false input.property]
    simp [leftVertexCount, p, side]
    rfl
  · rw [shoreVertices_true input.property]
    simp [rightVertexCount, p, side]
    rfl
  · apply List.ext_get
    · rw [List.length_map, List.length_ofFn, physicalInput_edgeLength input.property]
    · intro n left right
      let e : Fin p.val.edges.length := ⟨n, by simpa only [List.length_ofFn] using right⟩
      have printed := physicalInput_edgeRead input.property e
      have sideRead := physicalSide_edge input.property e
      let raw := p.val.toGraph (Classical.choose p.property)
      have source : side (raw.src e) = true := sideRead.1
      have target : side (raw.dst e) = false := sideRead.2
      have src : (orientedGraph p side).src e = raw.dst e := by
        simp [orientedGraph, edgeFlip, PlanarCounting.Statement.MultiGraph.reorient, raw, source]
      have dst : (orientedGraph p side).dst e = raw.src e := by
        simp [orientedGraph, edgeFlip, PlanarCounting.Statement.MultiGraph.reorient, raw, source]
      change (g.edges.map (reindexEdge (shoreVertices g false, shoreVertices g true))).get _ =
        (List.ofFn (fun j : Fin p.val.edges.length =>
          (leftTagNumber (shoreTag p side ((orientedGraph p side).src j)),
           rightTagNumber (shoreTag p side ((orientedGraph p side).dst j))))).get _
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      change reindexEdge (shoreVertices g false, shoreVertices g true)
          (g.edges.get (Fin.cast (physicalInput_edgeLength input.property) e)) =
        (leftTagNumber (shoreTag p side ((orientedGraph p side).src e)),
          rightTagNumber (shoreTag p side ((orientedGraph p side).dst e)))
      rw [src, dst, SymPlGH.GHStatement.leftTagNumber_eq_vertexList_idxOf p side _ target,
        SymPlGH.GHStatement.rightTagNumber_eq_vertexList_idxOf p side _ source]
      unfold reindexEdge
      rw [shoreVertices_false input.property, shoreVertices_true input.property]
      congr 1
      · exact congrArg (fun n => (((leftVertexSet p side).sort (· ≤ ·)).map Fin.val).idxOf n)
          (congrArg Prod.snd printed).symm
      · exact congrArg (fun n => ((((leftVertexSet p side)ᶜ).sort (· ≤ ·)).map Fin.val).idxOf n)
          (congrArg Prod.fst printed).symm

/-- The edge-derived shore numbering is written in the official
two-sorted plane encoding by a standard polynomial-time machine. -/
def nativeBarePlaneProgram (permitted : Bool → ℕ → Prop) :
    Program {g : MixedCode // NativeBareValid permitted g} PlaneInput
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeBareValid permitted))
      publicInputBits := by
  let source := encoding.restrict (NativeBareValid permitted)
  have numeric : FP source (BitEncoding.ofLocal graphNumericEncoding)
      (fun input => nativeBareNumericCode input.val) :=
    FP.transportInput (ea := source) (eb := encoding)
      (view := Subtype.val) (fun _ => rfl) fp_nativeBareNumericCode
  have printer := numeric.comp (FP.ofLocalProgram GraphCode.numericToPublicProgram)
  have typed : FP source (BitEncoding.ofLocal publicInputBits) nativeBarePlaneInput := by
    apply printer.transportOutput
    intro input
    change SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
      (GraphCode.numericToPublicProgram.run (nativeBareNumericCode input.val))) =
      SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode (nativeBarePlaneInput input).val)
    rw [GraphCode.numericToPublicProgram_run, nativeBareNumericCode_eq]
  exact typed.toLocalProgram publicInputBits (fun _ => rfl)

/-- The bare plane program computes the bare plane input of a valid code. -/
@[simp] theorem nativeBarePlaneProgram_run (permitted : Bool → ℕ → Prop)
    (input : {g : MixedCode // NativeBareValid permitted g}) :
    (nativeBarePlaneProgram permitted).run input = nativeBarePlaneInput input := rfl

end SymPlGH.TwoSorted.NativeColumnCoupon
