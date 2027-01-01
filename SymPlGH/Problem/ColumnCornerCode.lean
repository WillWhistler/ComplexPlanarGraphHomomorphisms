module

public import SymPlGH.Problem.ComputedRotationMap
public import PlanarHom.PlanarityLRDirectMachines
public import PlanarHom.SelectedStretchMachines

/-!
# Costed labelled row-corner graph code

The writer keeps the source occurrence list and every unary mark.
For each source edge it adds one label-one chord between its column
end and the column end of its computed row successor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityLRDirect PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRRealization
open PlanarHom.ListContextMachines

private abbrev N := BitEncoding.nat
private abbrev edgeBits := N.prod (N.prod N)
private abbrev edgeCtx := MixedCode.encoding.prod N

/-- The edge index of the successor of the chosen row incidence. -/
def rowSuccessor (g : MixedCode) (edge : ℕ) : ℕ :=
  (directRotation g (decideAligned g).2 (edge, true)).1

/-- The row successor of an edge is the edge of its computed rotation successor. -/
theorem rowSuccessor_read (g : MixedCode) {b u : ℕ} (valid : g.Valid b u)
    (e : Fin g.edges.length) :
    rowSuccessor g e.val = (SymPlGH.Medial.computedRotation g valid (e, true)).1.val := by
  exact (congrArg Prod.fst (directRotationRows_erase g valid (decideAligned g).2 (e, true))).symm

def lookupEdge (g : MixedCode) (index : ℕ) : ℕ × (ℕ × ℕ) :=
  g.edges.getD index (0, 0, 0)

/-- One label-one chord, with both endpoints read at the column ends. -/
def cornerArc (g : MixedCode) (edge : ℕ) : ℕ × (ℕ × ℕ) :=
  ((lookupEdge g edge).2.1, (lookupEdge g (rowSuccessor g edge)).2.1, 1)

/-- Add a corner arc for every edge of a mixed code. -/
def addCornerArcs (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges ++ (List.range g.edges.length).map (cornerArc g), g.unaries⟩

private theorem fp_rowSuccessor : FP edgeCtx N (fun p => rowSuccessor p.1 p.2) := by
  have dart := (fp_snd MixedCode.encoding N).pair (fp_const edgeCtx BitEncoding.bool true)
  exact (((fp_fst MixedCode.encoding N).pair dart).comp fp_decidedRotation).comp
    (fp_fst N BitEncoding.bool)

private theorem fp_lookupEdge : FP edgeCtx edgeBits (fun p => lookupEdge p.1 p.2) := by
  let zero : ℕ × (ℕ × ℕ) := (0, 0, 0)
  have edges := (fp_fst MixedCode.encoding N).comp MixedCode.fp_edges
  have index := (fp_snd MixedCode.encoding N).pair (fp_const edgeCtx edgeBits zero)
  exact (edges.pair index).comp (PlanarHom.DynamicListIndexMachines.fp_getDWithDefault edgeBits zero)

private theorem fp_cornerArc : FP edgeCtx edgeBits (fun p => cornerArc p.1 p.2) := by
  let dst := (fp_snd N (N.prod N)).comp (fp_fst N N)
  have first := fp_lookupEdge.comp dst
  have last := (((fp_fst MixedCode.encoding N).pair fp_rowSuccessor).comp fp_lookupEdge).comp dst
  exact first.pair (last.pair (fp_const edgeCtx N 1))

/-- The actual occurrence word is written by a standard polynomial-time
machine, with one new entry for each encoded old edge. -/
theorem fp_addCornerArcs : FP MixedCode.encoding MixedCode.encoding addCornerArcs := by
  let M := MixedCode.encoding
  have size := MixedCode.fp_edges.comp (PlanarHom.ListUnaryLengthMachine.fp_length edgeBits)
  have range := size.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have added := ((fp_id M).pair range).comp
    (fp_mapWithContext M N edgeBits (fun p => cornerArc p.1 p.2) fp_cornerArc)
  have edges := (MixedCode.fp_edges.pair added).comp (PlanarHom.ListMutationMachines.fp_append edgeBits)
  exact (MixedCode.fp_vertices.pair (edges.pair MixedCode.fp_unaries)).transportOutput
    (by intro g; rfl)

/-- The printed chord endpoints are precisely the column ends
of the typed computed row successor. -/
theorem cornerArc_read (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (e : Fin g.edges.length) :
    let next := (SymPlGH.Medial.computedRotation g valid (e, true)).1
    cornerArc g e.val = ((g.edges.get e).2.1, (g.edges.get next).2.1, 1) := by
  let next := (SymPlGH.Medial.computedRotation g valid (e, true)).1
  have rotates : rowSuccessor g e.val = next.val := rowSuccessor_read g valid e
  simp only [cornerArc, lookupEdge, rotates, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem e.isLt, List.getElem?_eq_getElem next.isLt, Option.getD_some, List.get_eq_getElem]
  rfl

/-- The writer changes the binary alphabet from one symbol to two and
retains the entire original unary alphabet. -/
theorem addCornerArcs_valid (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u) :
    (addCornerArcs g).Valid 2 u := by
  refine ⟨?_, valid.2⟩
  intro edge member
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨src, dst, label⟩ := valid.1 edge old
    exact ⟨src, dst, label.trans (by decide)⟩
  · obtain ⟨index, bound, rfl⟩ := List.mem_map.mp fresh
    let e : Fin g.edges.length := ⟨index, List.mem_range.mp bound⟩
    let f := (SymPlGH.Medial.computedRotation g valid (e, true)).1
    have read := cornerArc_read g valid e
    change cornerArc g index = ((g.edges.get e).2.1, (g.edges.get f).2.1, 1) at read
    rw [read]
    exact ⟨(valid.1 _ (List.get_mem ..)).2.1, (valid.1 _ (List.get_mem ..)).2.1, show 1 < 2 by decide⟩

end SymPlGH.TwoSorted.ColumnCorners
