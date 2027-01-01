module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoubledContour
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicReplacementProgram
public import PlanarHom.PlanarityLRGlobalEulerIsolates
public import PlanarHom.FisherExpansionConnected
public import PlanarHom.PlaneDrawingFiniteDisjointUnion
public import PlanarHom.PlaneDrawingEdgeless

/-!
# Planarity of the degree-unrestricted XZZ query host

Use each nonempty DFS component of the actual LR rows. Its computed
contour and planar Euler equation give a drawing of its literal doubled
polygon. An isolated source vertex contributes no polygon darts. The
finite disjoint union restores the exact public host occurrence labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open Classical
open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints PlanarHom.FinitePermutationCycles
open PlanarHom.ParallelSource RotationContour

private abbrev ComponentDoubleEdge (g : MixedCode) (r : Root g) :=
  ComponentEdge g r.val.val × Fin 2

private def componentDoubleEdgeEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (Σ r : Root g, ComponentDoubleEdge g r) ≃ Fin g.edges.length × Fin 2 :=
  (Equiv.sigmaProdDistrib _ _).symm.trans
    (Equiv.prodCongr (componentEdgeSigmaEquiv g hg) (Equiv.refl _))

private def componentDoubleDartEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (Σ r : Root g, Dart (ComponentDoubleEdge g r)) ≃ Dart (Fin g.edges.length × Fin 2) :=
  (Equiv.sigmaProdDistrib _ _).symm.trans
    (Equiv.prodCongr (componentDoubleEdgeEquiv g hg) (Equiv.refl _))

private def componentDoublePolygonEdgeEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (Σ r : Root g, ComponentDoubleEdge g r ⊕ Dart (ComponentDoubleEdge g r)) ≃
      (Fin g.edges.length × Fin 2) ⊕ Dart (Fin g.edges.length × Fin 2) :=
  (Equiv.sigmaSumDistrib _ _).trans
    (Equiv.sumCongr (componentDoubleEdgeEquiv g hg) (componentDoubleDartEquiv g hg))

private theorem componentDoubleDartEquiv_copy
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) (r : Root g)
    (a : Dart (ComponentEdge g r.val.val)) (i : Fin 2) :
    componentDoubleDartEquiv g hg ⟨r, copyDart a i⟩ =
      copyDart (componentDartLift g r.val.val a) i := rfl

private theorem componentDoublePolygon_dst
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) (R : RotationRows (g.toMultiGraph hg))
    (r : Root g) (a : Dart (ComponentDoubleEdge g r)) :
    componentDoubleDartEquiv g hg
        ⟨r, (caiFuXZZDoublePolygon (componentRows g hg r.val.val R)).dst (.inr a)⟩ =
      (caiFuXZZDoublePolygon R).dst (.inr (componentDoubleDartEquiv g hg ⟨r,a⟩)) := by
  let b := baseDart a
  let i := caiFuXZZLocalPairIndex a
  have ha : copyDart b i = a := caiFuXZZ_copy_base a
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rw [← ha, componentDoubleDartEquiv_copy]
  rcases hi i with hz | hone
  · rw [hz, doubledPolygon_dst_copy_zero, doubledPolygon_dst_copy_zero,
      componentDoubleDartEquiv_copy]
  · rw [hone, doubledPolygon_dst_copy_one, doubledPolygon_dst_copy_one,
      componentDoubleDartEquiv_copy, componentRows_rotation_lift]

private def componentDoublePolygonIncidenceEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) (R : RotationRows (g.toMultiGraph hg)) :
    MultiGraph.IncidenceEquiv
      (MultiGraph.finiteDisjointUnion
        (fun r : Root g => caiFuXZZDoublePolygon (componentRows g hg r.val.val R)))
      (caiFuXZZDoublePolygon R) where
  vertex := componentDoubleDartEquiv g hg
  edge := componentDoublePolygonEdgeEquiv g hg
  src_eq e := by rcases e with ⟨r,e | a⟩ <;> rfl
  dst_eq e := by
    rcases e with ⟨r,e | a⟩
    · rfl
    · exact (componentDoublePolygon_dst g hg R r a).symm

private theorem componentComputedDoublePolygon_planar
    (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut) (r : Root g) :
    (caiFuXZZDoublePolygon (componentRows g hp.1 r.val.val
      (directRotationRows g hp.1 (decideAligned g).2))).Planar := by
  let R := directRotationRows g hp.1 (decideAligned g).2
  let P := componentRows g hp.1 r.val.val R
  let H := componentGraph g hp.1 r.val.val
  by_cases hempty : IsEmpty (ComponentEdge g r.val.val)
  · let _ := hempty
    exact MultiGraph.planar_of_isEmpty_edges _
  let _ : Nonempty (ComponentEdge g r.val.val) := not_isEmpty_iff.mp hempty
  let a : Dart (ComponentEdge g r.val.val) := (Classical.choice inferInstance,true)
  let S := Finset.univ.filter (fun e : ComponentEdge g r.val.val => componentSelected g r.val.val e = true)
  have hcontour : flipped P.rotation S = componentContour g hp.1 r.val.val R := by
    apply Equiv.ext
    intro b
    simp only [flipped_apply, componentContour, contourPermutation, Equiv.trans_apply]
    congr 1
    cases h : componentSelected g r.val.val b.1 <;> simp [S, h, partialReverse]
  have hconnected : ∀ u v, H.componentSetoid Finset.univ u v :=
    componentGraph_connected g hp.1 r.val r.property
  have htree : Fintype.card (ComponentVertex g r.val.val) = 1 + S.card := by
    have he := component_selected_edges_add_one g hp.1 r.val r.property
    calc
      _ = Nat.card (ComponentVertex g r.val.val) := Nat.card_eq_fintype_card.symm
      _ = _ := he.symm
      _ = 1 + S.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm]
        congr 1
  have heuler : Fintype.card (ComponentVertex g r.val.val) + count P.facePerm =
      Fintype.card (ComponentEdge g r.val.val) + 2 := by
    have he := planar_computed_component_euler g hp r.val r.property
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
    exact he
  exact caiFuXZZDoublePolygon_planar_of_componentContour P S a
    (fun b => hcontour ▸ componentContour_singleCycle g hp.1 r.val.val R a b)
    hconnected (Fisher.incident_of_connected hconnected) htree heuler

/-- Planar input supplies an actual drawing of its **computed** XZZ
doubled polygon. This covers disconnected graphs and all source degrees. -/
theorem cai_fu_xzz_general_public_computed_host_planarity :
    CaiFuXZZGeneralPublicComputedHostPlanarity := by
  intro input
  let g := input.val.toPlanarHomMixedCode
  let hp := input.to_planar_hom_mixed_planar_valid
  let R := caiFuXZZGeneralPublicDirectRows input
  have hfamily : (MultiGraph.finiteDisjointUnion
      (fun r : Root g => caiFuXZZDoublePolygon (componentRows g hp.1 r.val.val R))).Planar := by
    apply MultiGraph.finiteDisjointUnion_planar
      (fun _ => inferInstance) (fun _ => inferInstance)
    exact componentComputedDoublePolygon_planar g hp
  exact (componentDoublePolygonIncidenceEquiv g hp.1 R).planar_iff.mp hfamily

end SymPlGH.Bridge
