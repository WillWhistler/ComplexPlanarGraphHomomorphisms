module

public import SymPlGH.Problem.Matching.MatchingBoundaryFullValue

/-!
# Induced labelled matching graphs on retained vertices

The surviving vertices and edges are enumerated in their original
label order. The resulting finite edge family has exactly the principal
submatrix of the original skew adjacency, so its Pfaffian is the
principal Pfaffian on the retained vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical
noncomputable section

/-- Original labelled edges whose two endpoints survive vertex deletion. -/
def activeEdgeSet {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N) (active : Finset (Fin N)) :
    Finset (Fin e) :=
  Finset.univ.filter fun row =>
    (edges row).source ∈ active ∧ (edges row).target ∈ active

@[simp] theorem mem_activeEdgeSet {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N) (active : Finset (Fin N))
    (row : Fin e) :
    row ∈ activeEdgeSet edges active ↔
      (edges row).source ∈ active ∧ (edges row).target ∈ active := by
  simp [activeEdgeSet]

/-- The surviving vertices in their original label order. -/
def activeVertexPlacement {N m : ℕ}
    (active : Finset (Fin N)) (hactive : active.card = 2 * m) :
    Fin (2 * m) ↪o Fin N :=
  active.orderEmbOfFin hactive

/-- The surviving edge rows in their original label order. -/
def activeEdgePlacement {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N) (active : Finset (Fin N)) :
    Fin (activeEdgeSet edges active).card ↪o Fin e :=
  (activeEdgeSet edges active).orderEmbOfFin rfl

/-- Reindex each surviving labelled edge to the sorted surviving vertices. -/
def inducedEdgeFamily {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m) :
    Fin (activeEdgeSet edges active).card → Edge K (2 * m) :=
  fun row =>
    let original := activeEdgePlacement edges active row
    let ends := (mem_activeEdgeSet edges active original).mp
      ((activeEdgeSet edges active).orderEmbOfFin_mem rfl row)
    let vertexIso := active.orderIsoOfFin hactive
    { source := vertexIso.symm ⟨(edges original).source, ends.1⟩
      target := vertexIso.symm ⟨(edges original).target, ends.2⟩
      distinct := by
        intro h
        have h' := congrArg (fun v : Fin (2 * m) =>
          (vertexIso v).val) h
        simp only [OrderIso.apply_symm_apply] at h'
        exact (edges original).distinct h'
      weight := (edges original).weight }

/-- Reindexing retains the weight of each labelled edge. -/
theorem inducedEdgeFamily_weight {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (row : Fin (activeEdgeSet edges active).card) :
    (inducedEdgeFamily edges active hactive row).weight =
      (edges (activeEdgePlacement edges active row)).weight := by
  rfl

/-- The source endpoint of each induced edge maps to its original label. -/
theorem inducedEdgeFamily_source {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (row : Fin (activeEdgeSet edges active).card) :
    activeVertexPlacement active hactive
      (inducedEdgeFamily edges active hactive row).source =
        (edges (activeEdgePlacement edges active row)).source := by
  change ((active.orderIsoOfFin hactive)
    ((active.orderIsoOfFin hactive).symm
      ⟨(edges (activeEdgePlacement edges active row)).source,
        (mem_activeEdgeSet edges active _).mp
          ((activeEdgeSet edges active).orderEmbOfFin_mem rfl row) |>.1⟩)).val = _
  simp

/-- The target endpoint of each induced edge maps to its original label. -/
theorem inducedEdgeFamily_target {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (row : Fin (activeEdgeSet edges active).card) :
    activeVertexPlacement active hactive
      (inducedEdgeFamily edges active hactive row).target =
        (edges (activeEdgePlacement edges active row)).target := by
  change ((active.orderIsoOfFin hactive)
    ((active.orderIsoOfFin hactive).symm
      ⟨(edges (activeEdgePlacement edges active row)).target,
        (mem_activeEdgeSet edges active _).mp
          ((activeEdgeSet edges active).orderEmbOfFin_mem rfl row) |>.2⟩)).val = _
  simp

/-- Each induced oriented edge has the same matrix contribution on
surviving vertices as its original labelled edge. -/
theorem inducedEdgeFamily_edgeEntry
    {K : Type} [AddGroup K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (row : Fin (activeEdgeSet edges active).card)
    (i j : Fin (2 * m)) :
    edgeEntry (inducedEdgeFamily edges active hactive row) i j =
      edgeEntry (edges (activeEdgePlacement edges active row))
        (activeVertexPlacement active hactive i)
        (activeVertexPlacement active hactive j) := by
  let p := activeVertexPlacement active hactive
  let reduced := inducedEdgeFamily edges active hactive row
  let original := edges (activeEdgePlacement edges active row)
  have hsource : p reduced.source = original.source :=
    inducedEdgeFamily_source edges active hactive row
  have htarget : p reduced.target = original.target :=
    inducedEdgeFamily_target edges active hactive row
  have hweight : reduced.weight = original.weight :=
    inducedEdgeFamily_weight edges active hactive row
  have hsourceEq (vertex : Fin (2 * m)) :
      vertex = reduced.source ↔ p vertex = original.source := by
    rw [← hsource]
    exact (p.injective.eq_iff).symm
  have htargetEq (vertex : Fin (2 * m)) :
      vertex = reduced.target ↔ p vertex = original.target := by
    rw [← htarget]
    exact (p.injective.eq_iff).symm
  change edgeEntry reduced i j = edgeEntry original (p i) (p j)
  unfold edgeEntry
  simp only [hsourceEq, htargetEq, hweight]

/-- The skew adjacency of the induced labelled graph is the sorted
principal submatrix of the original skew adjacency. -/
theorem skewAdjacency_inducedEdgeFamily
    {K : Type} [AddCommGroup K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (i j : Fin (2 * m)) :
    skewAdjacency (inducedEdgeFamily edges active hactive) i j =
      skewAdjacency edges
        (activeVertexPlacement active hactive i)
        (activeVertexPlacement active hactive j) := by
  let p := activeVertexPlacement active hactive
  let s := activeEdgeSet edges active
  have hi : p i ∈ active :=
    active.orderEmbOfFin_mem hactive i
  have hj : p j ∈ active :=
    active.orderEmbOfFin_mem hactive j
  have hout (row : Fin e) (hrow : row ∉ s) :
      edgeEntry (edges row) (p i) (p j) = 0 := by
    apply edgeEntry_eq_zero_of_not_fits
    intro hfits
    apply hrow
    apply (mem_activeEdgeSet edges active row).mpr
    rcases hfits with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
    · exact ⟨hsrc ▸ hi, htgt ▸ hj⟩
    · exact ⟨htgt ▸ hj, hsrc ▸ hi⟩
  calc
    skewAdjacency (inducedEdgeFamily edges active hactive) i j =
        ∑ row : Fin s.card,
          edgeEntry (edges (activeEdgePlacement edges active row))
            (p i) (p j) := by
      unfold skewAdjacency
      apply Finset.sum_congr rfl
      intro row _
      exact inducedEdgeFamily_edgeEntry edges active hactive row i j
    _ = ∑ row ∈ s, edgeEntry (edges row) (p i) (p j) := by
      exact sum_orderEmbOfFin s rfl
        (fun row => edgeEntry (edges row) (p i) (p j))
    _ = ∑ row : Fin e, edgeEntry (edges row) (p i) (p j) := by
      exact Finset.sum_subset (Finset.subset_univ s)
        (fun row _ hrow => hout row hrow)
    _ = skewAdjacency edges (p i) (p j) := rfl

/-- The principal Pfaffian on a retained even vertex set is the
Pfaffian of its explicitly reindexed induced labelled graph. -/
theorem pfaffianSet_skewAdjacency_eq_induced
    {K : Type} [Field K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m) :
    pfaffianSet (skewAdjacency edges) active =
      pfaffian (skewAdjacency
        (inducedEdgeFamily edges active hactive)) := by
  rw [pfaffianSet_eq_orderEmbOfFin
    (skewAdjacency edges) active hactive ⟨m, by omega⟩]
  unfold pfaffianIndexed
  congr 1
  funext i j
  exact (skewAdjacency_inducedEdgeFamily
    edges active hactive i j).symm

end
end SymPlGH.GHStatement
