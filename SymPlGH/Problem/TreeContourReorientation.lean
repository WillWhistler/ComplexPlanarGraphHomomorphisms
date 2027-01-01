module

public import SymPlGH.Problem.TreeContourValue
public import PlanarHom.PlanarityLRContourReorientation

/-!
# Transport of a contour across an edge reorientation

The dart permutation moves the entire arm table with its port.
The contracted variable still belongs to the same edge occurrence,
so the transport preserves the literal tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData SymPlGH.Bridge
open scoped Classical

variable {V E C K : Type} [Fintype E] [Fintype C] [Field K] [DecidableEq E]

omit [Fintype E] in
theorem sumWireColours_comp (orient : Equiv.Perm (Dart E))
    (edge : ∀ a, (orient a).1 = a.1) (internal : List E)
    (value : (Dart E → C) → K) (pins : Dart E → C) :
    sumWireColours internal value (pins ∘ orient) =
      sumWireColours internal (fun p => value (p ∘ orient)) pins := by
  induction internal generalizing pins with
  | nil => rfl
  | cons e internal ih =>
    simp only [sumWireColours_cons]
    apply Finset.sum_congr rfl
    intro c _
    have move : setWireColour (pins ∘ orient) e c = setWireColour pins e c ∘ orient := by
      funext a
      simp only [setWireColour,Function.comp_apply,edge]
    rw [move,ih]

omit [DecidableEq E] in
theorem vertexStarValue_comp (G H : MultiGraph V E) (orient : Equiv.Perm (Dart E))
    (host : ∀ a, (G.dartPair (orient a)).1 = (H.dartPair a).1)
    (table : Dart E → Matrix C C K) (v : V) (pins : Dart E → C) :
    vertexStarValue H (table ∘ orient) v (fun a => pins (orient a.val)) =
      vertexStarValue G table v (fun a => pins a.val) := by
  let index : HostDart H v ≃ HostDart G v :=
    orient.subtypeEquiv (fun a => by rw [host])
  unfold vertexStarValue
  apply Finset.sum_congr rfl
  intro x _
  exact Fintype.prod_equiv index _ _ (fun a => rfl)

omit [Fintype E] [Fintype C] [DecidableEq E] in
theorem TreeContourReorientation.contourAssignment_map (orient : Equiv.Perm (Dart E)) (word : List (Dart E))
    (pins : Dart E → C) :
    contourAssignment (word.map orient) pins ∘ Fin.cast (List.length_map orient).symm =
      contourAssignment word (pins ∘ orient) := by
  funext i
  simp only [Function.comp_apply,contourAssignment,List.get_eq_getElem,
    Fin.val_cast,List.getElem_map]
open TreeContourReorientation

/-- Reorienting occurrences preserves a tree disk, its port order,
and the scalar at each assignment of residual wire colours. -/
def TreeContourDisk.pullDarts {conjugate : K →+* K} {tables : Set (Matrix C C K)}
    {G H : MultiGraph V E} (orient : Equiv.Perm (Dart E))
    (edge : ∀ a, (orient a).1 = a.1)
    (host : ∀ a, (G.dartPair (orient a)).1 = (H.dartPair a).1)
    {table : Dart E → Matrix C C K} {vertices : List V} {internal : List E}
    {word : List (Dart E)}
    (D : TreeContourDisk conjugate tables H (table ∘ orient) vertices internal word) :
    TreeContourDisk conjugate tables G table vertices internal (word.map orient) := by
  refine ⟨D.disk.castPortCount (List.length_map orient).symm,?_⟩
  intro pins
  rw [OrderedGraphDisk.tensor_castPortCount,contourAssignment_map,D.value,
    sumWireColours_comp orient edge]
  apply sumWireColours_congr
  intro p
  unfold contourVertexProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact vertexStarValue_comp G H orient host table v p

end SymPlGH
