module

public import SymPlGH.Problem.WireColouring
public import SymPlGH.Problem.WeightedVertexStar

/-! Exact weighted vertex stars for complete ordered dart rows. -/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open scoped Classical Matrix

variable {V E C K : Type} [Fintype E] [Fintype C] [Field K] [DecidableEq C]

private def rowHostIndex {G : MultiGraph V E} {v : V} (row : List (Dart E)) (nodup : row.Nodup)
    (complete : ∀ a, a ∈ row ↔ (G.dartPair a).1 = v) : Fin row.length ≃ HostDart G v := by
  let index (i : Fin row.length) : HostDart G v :=
    ⟨row.get i,(complete _).mp (List.get_mem _ _)⟩
  apply Equiv.ofBijective index
  constructor
  · intro i j same
    apply Fin.ext
    exact nodup.getElem_inj_iff.mp (congrArg Subtype.val same)
  · intro a
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((complete a.val).mpr a.property)
    exact ⟨i,Subtype.ext hi⟩

/-- Any ordering of the complete host row gives a certified star.
The tensor reads the same occurrence data in that exact order. -/
theorem exists_orderedDartStar (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (identity : 1 ∈ tables)
    (G : MultiGraph V E) (table : Dart E → Matrix C C K) (labels : ∀ a, table a ∈ tables)
    (v : V) (row : List (Dart E)) (nodup : row.Nodup)
    (complete : ∀ a, a ∈ row ↔ (G.dartPair a).1 = v) :
    ∃ D : OrderedGraphDisk conjugate tables row.length, ∀ pins : Dart E → C,
      D.tensor (fun i => pins (row.get i)) = vertexStarValue G table v (fun a => pins a.val) := by
  obtain ⟨D,value⟩ := OrderedGraphDisk.exists_weightedVertexStar
    (conjugate := conjugate) identity (fun i => table (row.get i)) (fun i => labels (row.get i))
  refine ⟨D,?_⟩
  intro pins
  rw [value,vertexStarValue]
  apply Finset.sum_congr rfl
  intro c _
  exact Fintype.prod_equiv (rowHostIndex row nodup complete) _ _ (fun _ => rfl)

end SymPlGH
