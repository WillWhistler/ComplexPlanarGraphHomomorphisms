module

public import SymPlGH.Problem.Graph.GraphValueIsomorphism
public import PlanarHom.SelectedStretchMachines
public import PlanarHom.ListContextMachines
public import PlanarHom.LocalListRecode
public import PlanarHom.ListFilterMachines
public import PlanarHom.ListUnaryLengthMachine
public import PlanarHom.ArithmeticCircuitPrimitives

/-!
# A printed side bit for every public GH vertex

The parity solver returns a sparse numeric assignment. This machine
enumerates the declared vertex range and prints its lookup bit for each
vertex, including isolated vertices. The output has exactly the unary
vertex count in bits and is the side table used by the typed compiler.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.UnaryArithmeticMachines
open PlanarHom.PlanarityParitySolver
open PlanarHom.BipartiteRankTwoTractability
open SymPlGH.Complexity.Structured

noncomputable section

/-- The side bit of every vertex. -/
def bipartiteSideTable (input : PlaneGraphInput) : List Bool :=
  (List.range input.val.vertices).map fun vertex =>
    lookup (bipartiteColoring input).2 vertex

/-- The side table has one entry per vertex. -/
@[simp] theorem bipartiteSideTable_length
    (input : PlaneGraphInput) :
    (bipartiteSideTable input).length = input.val.vertices := by
  simp [bipartiteSideTable]

private theorem range_filter_length_eq_card
    (predicate : ℕ → Bool) (count : ℕ) :
    ((List.range count).filter predicate).length =
      ((Finset.range count).filter
        (fun vertex => predicate vertex = true)).card := by
  induction count with
  | zero => simp
  | succ count ih =>
      cases hp : predicate count <;>
        simp [List.range_succ, Finset.range_add_one,
          Finset.filter_insert, List.filter_append, ih, hp]

private theorem fin_filter_card_eq_range_filter_card
    (predicate : ℕ → Bool) (count : ℕ) :
    (Finset.univ.filter
      (fun vertex : Fin count => predicate vertex.val = true)).card =
      ((Finset.range count).filter
        (fun vertex => predicate vertex = true)).card := by
  classical
  apply Finset.card_bij (fun vertex _ => vertex.val)
  · intro vertex hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr vertex.isLt,
        (Finset.mem_filter.mp hmem).2⟩
  · intro first _ second _ heq
    exact Fin.ext heq
  · intro vertex hmem
    have hlt := Finset.mem_range.mp
      (Finset.mem_filter.mp hmem).1
    refine ⟨⟨vertex, hlt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩

/-- Filtering a mapped list by a predicate keeps as many entries as filtering the original list by
    the predicate composed with the map. -/
theorem filter_map_length {α β : Type*}
    (entries : List α) (map : α → β) (predicate : β → Bool) :
    ((entries.map map).filter predicate).length =
      (entries.filter (fun entry => predicate (map entry))).length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases h : predicate (map entry) <;>
        simp [h, ih]

/-- The sorted left-shore count is the number of false entries in the
physically printed side table. -/
theorem leftVertexCount_eq_sideTable_false
    (input : PlaneGraphInput) :
    SymPlGH.TwoSorted.leftVertexCount input
      (bipartiteSide input) =
      ((bipartiteSideTable input).filter Bool.not).length := by
  let color : ℕ → Bool :=
    lookup (bipartiteColoring input).2
  let predicate : ℕ → Bool := fun vertex => !(color vertex)
  have hfin := fin_filter_card_eq_range_filter_card
    predicate input.val.vertices
  have hlist := range_filter_length_eq_card
    predicate input.val.vertices
  calc
    _ = (Finset.univ.filter
          (fun vertex : Fin input.val.vertices =>
            predicate vertex.val = true)).card := by
          apply congrArg Finset.card
          ext vertex
          simp only [SymPlGH.TwoSorted.leftVertexSet,
            Finset.mem_filter, Finset.mem_univ, true_and]
          change (color vertex.val = false) ↔
            (Bool.not (color vertex.val) = true)
          cases color vertex.val <;> decide
    _ = ((Finset.range input.val.vertices).filter
          (fun vertex => predicate vertex = true)).card := hfin
    _ = ((List.range input.val.vertices).filter predicate).length :=
      hlist.symm
    _ = ((bipartiteSideTable input).filter Bool.not).length := by
      simpa [bipartiteSideTable, predicate, color] using
        (filter_map_length (List.range input.val.vertices)
          (fun vertex => lookup (bipartiteColoring input).2 vertex)
          Bool.not).symm

/-- The sorted right-shore count is the number of true entries in the
physically printed side table. -/
theorem rightVertexCount_eq_sideTable_true
    (input : PlaneGraphInput) :
    SymPlGH.TwoSorted.rightVertexCount input
      (bipartiteSide input) =
      ((bipartiteSideTable input).filter id).length := by
  let color : ℕ → Bool :=
    lookup (bipartiteColoring input).2
  have hfin := fin_filter_card_eq_range_filter_card
    color input.val.vertices
  have hlist := range_filter_length_eq_card
    color input.val.vertices
  calc
    _ = (Finset.univ.filter
          (fun vertex : Fin input.val.vertices =>
            color vertex.val = true)).card := by
          apply congrArg Finset.card
          ext vertex
          simp only [Finset.mem_compl,
            SymPlGH.TwoSorted.leftVertexSet,
            Finset.mem_filter, Finset.mem_univ, true_and]
          change (¬color vertex.val = false) ↔
            color vertex.val = true
          cases color vertex.val <;> decide
    _ = ((Finset.range input.val.vertices).filter
          (fun vertex => color vertex = true)).card := hfin
    _ = ((List.range input.val.vertices).filter color).length :=
      hlist.symm
    _ = ((bipartiteSideTable input).filter id).length := by
      simpa [bipartiteSideTable, color] using
        (filter_map_length (List.range input.val.vertices)
          (fun vertex => lookup (bipartiteColoring input).2 vertex)
          id).symm

/-- The number of left vertices. -/
def printedLeftCount (input : PlaneGraphInput) : ℕ :=
  ((bipartiteSideTable input).filter Bool.not).length

/-- The number of right vertices. -/
def printedRightCount (input : PlaneGraphInput) : ℕ :=
  ((bipartiteSideTable input).filter id).length

/-- The printed left count is the left shore size. -/
theorem printedLeftCount_eq_shoreCount (input : PlaneGraphInput) :
    printedLeftCount input =
      SymPlGH.TwoSorted.leftVertexCount input
        (bipartiteSide input) :=
  (leftVertexCount_eq_sideTable_false input).symm

/-- The printed right count is the right shore size. -/
theorem printedRightCount_eq_shoreCount (input : PlaneGraphInput) :
    printedRightCount input =
      SymPlGH.TwoSorted.rightVertexCount input
        (bipartiteSide input) :=
  (rightVertexCount_eq_sideTable_true input).symm

/-- The source mixed-code word writes the complete side table in
polynomial time, including lookup at every isolated vertex. -/
theorem mixedSideTable_fp :
    FP MixedCode.encoding BitEncoding.bool.list
      (fun graph : MixedCode =>
        (List.range graph.vertices).map
          (fun vertex => lookup (coloring graph).2 vertex)) := by
  let contextCode := assignmentCode
  let indexCode := BitEncoding.nat
  let inputCode := contextCode.prod indexCode
  have hlookup : FP inputCode BitEncoding.bool
      (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ => lookup input.1 input.2) := by
    let index : FP inputCode indexCode Prod.snd :=
      fp_snd contextCode indexCode
    let assignment : FP inputCode contextCode Prod.fst :=
      fp_fst contextCode indexCode
    exact (index.pair assignment).comp fp_lookup
  have hassignment : FP MixedCode.encoding contextCode
      (fun graph : MixedCode => (coloring graph).2) :=
    fp_coloring.comp
      (fp_snd BitEncoding.bool assignmentCode)
  have hrange : FP MixedCode.encoding indexCode.list
      (fun graph : MixedCode => List.range graph.vertices) :=
    MixedCode.fp_vertices.comp
      PlanarHom.UnaryArithmeticMachines.fp_range
  exact (hassignment.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext contextCode indexCode
      BitEncoding.bool (fun input => lookup input.1 input.2)
        hlookup)

/-- The side table is polynomial-time computable. -/
theorem bipartiteSideTable_fp :
    FP publicInputBits BitEncoding.bool.list
      bipartiteSideTable := by
  have h := publicMixedCode_fp.comp mixedSideTable_fp
  change FP publicInputBits BitEncoding.bool.list
    (fun input : PlaneGraphInput =>
      (List.range input.val.vertices).map
        (fun vertex => lookup
          (coloring input.val.toPlanarHomMixedCode).2 vertex)) at h
  exact h

/-- Both shore counts have actual polynomial-time numeric writers from
the public graph word. The output convention here is PlanarHom unary. -/
theorem printedLeftCount_fp :
    FP publicInputBits BitEncoding.unaryNat printedLeftCount := by
  have hfilter := PlanarHom.ListFilterMachines.fp_filter
    BitEncoding.bool Bool.not
    (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary
      BitEncoding.bool Bool.not)
  exact (bipartiteSideTable_fp.comp hfilter).comp
    (PlanarHom.ListUnaryLengthMachine.fp_length BitEncoding.bool)

/-- The printed right count is computable in polynomial time from the public input, with unary
    output. -/
theorem printedRightCount_fp :
    FP publicInputBits BitEncoding.unaryNat printedRightCount := by
  have hfilter := PlanarHom.ListFilterMachines.fp_filter
    BitEncoding.bool id (fp_id BitEncoding.bool)
  exact (bipartiteSideTable_fp.comp hfilter).comp
    (PlanarHom.ListUnaryLengthMachine.fp_length BitEncoding.bool)

/-- A standard polynomial-time TM2 program prints the full side table
in the library's framed Boolean-list encoding. -/
def bipartiteSideTableProgram :
    Program PlaneGraphInput (List Bool)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding
        BitEncoding.bool.toFinEncoding) := by
  have hlocal := bipartiteSideTable_fp.comp
    (PlanarHom.LocalListRecode.fp_recode BitEncoding.bool)
  exact Program.ofPolytime _ _ bipartiteSideTable
    (by
      change SymPlGH.Complexity.PolytimeComputable
        publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding
          BitEncoding.bool.toFinEncoding)
        (bipartiteSideTable ∘ id) at hlocal
      simpa only [Function.comp_id] using hlocal)

/-- Running `bipartiteSideTableProgram` on `input` returns `bipartiteSideTable input`. -/
@[simp] theorem bipartiteSideTableProgram_run
    (input : PlaneGraphInput) :
    bipartiteSideTableProgram.run input =
      bipartiteSideTable input := rfl

end
end SymPlGH.GHStatement
