module

public import SymPlGH.Problem.NativeSeam.NativeSeamGlue
public import SymPlGH.Encoding.FiniteSigmaEnumeration

/-!
# Write the original marked pieces by occurrence

The numbered layout gathers one row per actual piece in piece
order. The edge chart transports a plane drawing to precisely
the edge list produced by that layout, with parallel edges kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.Encoding
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)
variable [Fintype C] [Fintype Wire]

abbrev NativeSeamNumberedLayout.couponAt := (Fintype.equivFin C).symm
open NativeSeamNumberedLayout

/-- Number the actual physical roster, keeping the shore counts. -/
def numberedLayout : NativeRailPlacement :=
  ((A.numberedGraph.leftVertices,A.numberedGraph.rightVertices),
    List.ofFn (A.numberedPiece ∘ couponAt (C := C)))

private abbrev width (i : Fin (Fintype.card C)) :=
  (A.input (couponAt i)).graph.val.edges.length

private def edgeName : ((i : Fin (Fintype.card C)) × Fin (width A i)) ≃ A.Edge :=
  Equiv.sigmaCongr (couponAt (C := C)) (fun _ => Equiv.refl _)

private def edgeList : List A.Edge :=
  (sigmaPortList (Fintype.card C) (width A)).map (edgeName A)

def NativeSeamNumberedLayout.edgeEnds (e : A.Edge) : ℕ × ℕ :=
  (A.address (A.graph.src e),A.address (A.graph.dst e))

/-- The edge rows of the numbered piece of a coupon list the endpoints of its local edges. -/
theorem numberedPiece_edges (c : C) :
    (A.numberedPiece c).edgeRows = List.ofFn (fun e : A.LocalEdge c => edgeEnds A ⟨c,e⟩) := by
  unfold numberedPiece
  rw [NativeRailPiece.fromPortAddresses_edgeRows]
  apply congrArg List.ofFn
  funext e
  apply Prod.ext
  · exact A.numberedPiece_address c ((A.localGraph c).src e)
  · exact A.numberedPiece_address c ((A.localGraph c).dst e)

private def edgeIndex : A.Edge ≃ Fin (edgeList A).length := by
  refine (Equiv.ofBijective (edgeList A).get ⟨?_,?_⟩).symm
  · have nodup : (edgeList A).Nodup :=
      (sigmaPortList_nodup _ _).map (edgeName A).injective
    exact fun _ _ equality => nodup.get_inj_iff.mp equality
  · intro e
    obtain ⟨i,read⟩ := List.mem_iff_get.mp
      (List.mem_map.mpr ⟨(edgeName A).symm e,mem_sigmaPortList _ _ _,(edgeName A).apply_symm_apply e⟩)
    exact ⟨i,read⟩

private theorem readEdgeList (rows : List (ℕ × ℕ)) (read : rows = (edgeList A).map (edgeEnds A))
    (e : A.Edge) :
    rows.get (finCongr ((congrArg List.length read).trans (List.length_map _)).symm (edgeIndex A e)) =
      edgeEnds A e := by
  subst rows
  simp only [List.get_eq_getElem,List.getElem_map]
  change edgeEnds A ((edgeList A).get (edgeIndex A e)) = _
  exact congrArg (edgeEnds A) ((edgeIndex A).symm_apply_apply e)

end SymPlGH.TwoSorted.NativeSeamGraph
