module

public import SymPlGH.Bridge.RotationContourPolygonLayout
public import PlanarHom.PlanarEdgeContractionExistence
public import PlanarHom.PlanarSeparatedTreeQuotient

/-!
# Planarity of the literal rotation polygon

Contract the private subdivision edges of the two-page contour
drawing. Their two-vertex supports are disjoint because the contour
is a permutation. This transfers the drawing to the polygon with
the original rotation and edge occurrence labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles

variable {E : Type} [Fintype E]

private def collapsePorts (C : Equiv.Perm (Dart E)) :
    SplitContourVertex E → Dart E := fun a => if a.2 then C a.1 else a.1

private def contourConnector (a : Dart E) : SplitContourEdge E := .inr (.inr a)
private def retainEdges : E ⊕ Dart E → SplitContourEdge E := Sum.map id Sum.inl

omit [Fintype E] in
private theorem connector_vertexSet_iff
    (C : Equiv.Perm (Dart E)) (S : Finset E) (a : Dart E)
    (p : SplitContourVertex E) :
    p ∈ (splitContour C S).rootedEdgeVertexSet (a,true) [contourConnector a] ↔
      collapsePorts C p = C a := by
  rcases p with ⟨b,c⟩
  cases c <;> simp [MultiGraph.rootedEdgeVertexSet, contourConnector,
    splitContour, collapsePorts, Prod.mk.injEq, C.apply_eq_iff_eq]

private theorem splitContour_contracted_planar
    (C : Equiv.Perm (Dart E)) (S : Finset E) (h : (splitContour C S).Planar) :
    ((splitContour C S).quotientGraph (collapsePorts C) retainEdges).Planar := by
  let G := splitContour C S
  obtain ⟨D⟩ := h.exists_polygonalDrawing
  apply D.planar_quotient_of_separated_trees
    (fun a : Dart E => (a,true)) (fun a => [contourConnector a])
  · intro a
    exact G.rootedInsertionOrder_singleton _ (splitContour_endpoints C S _)
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro p hp hq
    apply hab
    apply C.injective
    exact ((connector_vertexSet_iff C S a p).mp hp).symm.trans
      ((connector_vertexSet_iff C S b p).mp hq)
  · intro a
    exact ⟨(a,false), rfl⟩
  · intro e f h
    rcases e with e | e <;> rcases f with f | f <;> simp [retainEdges] at h ⊢
    all_goals exact h
  · intro p q
    simp only [D.drawing.point_mem_drawnTreeSupport_iff, connector_vertexSet_iff]
    constructor
    · intro h
      right
      refine ⟨C.symm (collapsePorts C p), ?_, ?_⟩
      · exact (C.apply_symm_apply _).symm
      · exact h.symm.trans (C.apply_symm_apply _).symm
    · rintro (rfl | ⟨a,hp,hq⟩)
      · rfl
      · exact hp.trans hq.symm
  · intro f a
    rcases f with f | f <;> simp [retainEdges, contourConnector]

/-- The literal Fisher polygon is planar if the selected flips put
all darts on one contour, and both the selected and complementary
flip sets split that contour as many times as their sizes allow. -/
theorem polygonGraph_planar_of_contour
    {V : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]
    (R : RotationRows G) (S : Finset E) (a : Dart E)
    (hsingle : ∀ b, (flipped R.rotation S).SameCycle a b)
    (hrot : count R.rotation = 1 + S.card)
    (hface : count R.facePerm + S.card = 1 + Fintype.card E)
    (hfix : ∀ b, R.rotation b ≠ b) : (Fisher.polygonGraph R).Planar := by
  let C := flipped R.rotation S
  obtain ⟨n, r, hr⟩ := exists_contour_numbering C a hsingle
  have hfixed (b : Dart E) : flipped C S b ≠ b := by
    simpa only [C, flipped_twice] using hfix b
  have hpairs (e f : E) (hef : e ≠ f) (hmem : e ∈ S ↔ f ∈ S) :
      PortNoncrossing (r (e,true)).val (r (e,false)).val
        (r (f,true)).val (r (f,false)).val := by
    by_cases he : e ∈ S
    · have hc : count (flipped C S) = 1 + S.card := by
        simpa only [C, flipped_twice] using hrot
      exact portNoncrossing_of_count_flipped C r hr S hc e f he (hmem.mp he) hef
    · have hc : count (flipped C Sᶜ) = 1 + Sᶜ.card := by
        have hle := Finset.card_le_univ S
        simp only [C, flipped_compl]
        change count R.facePerm = 1 + Sᶜ.card
        rw [Finset.card_compl]
        omega
      exact portNoncrossing_of_count_flipped C r hr Sᶜ hc e f
        (Finset.mem_compl.mpr he) (Finset.mem_compl.mpr (hmem.not.mp he)) hef
  have hd : (splitContour C S).Planar := ⟨splitContourDrawing C S r hr hfixed hpairs⟩
  have heq : (splitContour C S).quotientGraph (collapsePorts C) retainEdges =
      Fisher.polygonGraph R := by
    refine congrArg₂ (fun src dst =>
      (⟨src, dst⟩ : MultiGraph (Dart E) (E ⊕ Dart E))) ?_ ?_
    all_goals funext e; rcases e with e | b
    · rfl
    · rfl
    · rfl
    · change C (flipDart S b) = R.rotation b
      calc
        _ = flipped C S b := (flipped_apply C S b).symm
        _ = R.rotation b := by simp only [C, flipped_twice]
  rw [← heq]
  exact splitContour_contracted_planar C S hd

end SymPlGH.Bridge.RotationContour
