module

public import SymPlGH.Problem.Ising.IsingAmbientProbe
public import PlanarHom.RootedLabelledAttachment
public import PlanarHom.RootedSinglePendant
public import PlanarHom.PlaneDrawingReverse

/-!
# Planarity of a same-component bridge probe

The compiler output is a rooted attachment of the original probe with its
new pendant port. Its orientation and all original occurrence labels survive.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.RootedCodeMachines

private def probeVertexEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ PUnit ⊕ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) (show Fin 1 ≃ PUnit from {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => 0
    left_inv := fun i => (Fin.fin_one_eq_zero i).symm
    right_inv := fun _ => rfl })).trans (Equiv.sumComm _ _)

private def probeEdgeEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (1 + n) :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

private def rootedProbe {b : ℕ} (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) : RootedGraph (Fin probe.vertices) (Fin (1 + probe.edges.length)) :=
  ((probe.toMultiGraph valid).attachRooted RootedGraph.singlePendant.reverse probeRoot).reindex
    (probeVertexEquiv _) (probeEdgeEquiv _)

private def rootedProbeLabels {b : ℕ} (probe : MixedCode) (valid : probe.Valid b 0)
    (bridge : Fin b) : Fin (1 + probe.edges.length) → Fin b :=
  fun i => Sum.elim (fun e => ⟨(probe.edges.get e).2.2, (valid.1 _ (List.get_mem _ e)).2.2⟩)
    (fun _ => bridge) ((probeEdgeEquiv probe.edges.length).symm i)

private theorem probe_remap_edge {b : ℕ} (probe : MixedCode)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) (host : ℕ × MixedCode) :
    (probeTemplate probe probeRoot bridge).edges.map
      (remapEdge (probeTemplate probe probeRoot bridge) host.2.vertices [host.1]) =
      (host.1, host.2.vertices + probeRoot.val, bridge.val) ::
        probe.edges.map (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2)) := by
  simp only [probeTemplate, List.map_cons, List.map_map, Function.comp_def]
  congr 1
  · simp [remapEdge, remapVertex]
  · apply List.map_congr_left
    intro edge _
    simp [remapEdge, remapVertex]

private theorem rootedProbe_newEdges {b : ℕ} (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) (host : ℕ × MixedCode) :
    labelledNewEdges (rootedProbe probe valid probeRoot) (rootedProbeLabels probe valid bridge) host =
      (host.1, host.2.vertices + probeRoot.val, bridge.val) ::
        probe.edges.map (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2)) := by
  unfold labelledNewEdges
  rw [List.ofFn_add]
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  congr 1
  simpa [rootedProbe, rootedProbeLabels, probeEdgeEquiv, probeVertexEquiv,
    MultiGraph.reindex, MultiGraph.attachRooted, MixedCode.toMultiGraph, endpoint] using
      List.ofFn_getElem_eq_map probe.edges
        (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2))

/-- The fixed numeric compiler prints exactly the geometric rooted attachment. -/
private theorem attachProbe_eq_attachLabelled {b : ℕ} (probe : MixedCode) (valid : probe.Valid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) (host : ℕ × MixedCode) :
    attachProbe probe probeRoot bridge host =
      attachLabelled (rootedProbe probe valid probeRoot) (rootedProbeLabels probe valid bridge) host := by
  have edges := (probe_remap_edge probe probeRoot bridge host).trans
    (rootedProbe_newEdges probe valid probeRoot bridge host).symm
  simp only [attachProbe, attachTemplate, attachLabelled, edges]
  simp [probeTemplate]

/-- Attaching the fixed ordered probe preserves ordinary plane validity. -/
theorem attachProbe_planarValid {b : ℕ} (probe : MixedCode) (valid : probe.PlanarValid b 0)
    (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (host : MixedCode) (hostValid : host.PlanarValid b 0) (root : Fin host.vertices) :
    (attachProbe probe probeRoot bridge (root.val, host)).PlanarValid b 0 := by
  have pendant : (RootedGraph.singlePendant.reverse).Planar :=
    RootedGraph.singlePendant_planar.reverse
  have hProbe : (probe.toMultiGraph valid.1).Planar := (probe.planarValid_iff valid.1).mp valid
  have hRooted : (rootedProbe probe valid.1 probeRoot).Planar :=
    (MultiGraph.planar_reindex_iff _ _ _).mpr (hProbe.attachRooted pendant probeRoot)
  rw [attachProbe_eq_attachLabelled probe valid.1 probeRoot bridge]
  exact attachLabelled_planarValid _ hRooted _ host hostValid root

/-- Attaching a probe adds its vertices. -/
@[simp] theorem attachProbe_vertices {b : ℕ} (probe : MixedCode)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) (host : ℕ × MixedCode) :
    (attachProbe probe probeRoot bridge host).vertices = host.2.vertices + probe.vertices := rfl

/-- The original rows precede the bridge and the shifted probe rows. -/
theorem attachProbe_edges {b : ℕ} (probe : MixedCode)
    (probeRoot : Fin probe.vertices) (bridge : Fin b) (host : ℕ × MixedCode) :
    (attachProbe probe probeRoot bridge host).edges =
      host.2.edges ++ ((host.1, host.2.vertices + probeRoot.val, bridge.val) ::
        probe.edges.map (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2))) :=
  congrArg (host.2.edges ++ ·) (probe_remap_edge probe probeRoot bridge host)

open PlanarHom.GraphComponentCode in
/-- The bridge joins the two connected support graphs, also when either
has just one vertex. -/
theorem attachProbe_connected {b : ℕ} (probe : MixedCode) (valid : probe.Valid b 0)
    (probeConnected : (support probe).Connected)
    (probeRoot : Fin probe.vertices) (bridge : Fin b)
    (host : MixedCode) (hostValid : host.Valid b 0)
    (hostConnected : (support host).Connected) (root : Fin host.vertices) :
    (support (attachProbe probe probeRoot bridge (root.val, host))).Connected := by
  let output := attachProbe probe probeRoot bridge (root.val, host)
  have outputValid : output.Valid b 0 := attachProbe_valid probe valid probeRoot bridge host hostValid root
  have rootLt : root.val < output.vertices := root.isLt.trans_le (Nat.le_add_right _ _)
  have edges := attachProbe_edges probe probeRoot bridge (root.val, host)
  change output.edges = _ at edges
  refine (SimpleGraph.connected_iff_exists_forall_reachable (support output)).mpr ⟨⟨root.val, rootLt⟩, ?_⟩
  intro vertex
  apply (support_reachable_iff output outputValid _ vertex).mpr
  change Reach output.edges root.val vertex.val
  by_cases old : vertex.val < host.vertices
  · have keep : Adjacent host.edges ≤ Adjacent output.edges := by
      rintro u v ⟨hne, e, he, ordered⟩
      exact ⟨hne, e, edges.symm ▸ List.mem_append.mpr (Or.inl he), ordered⟩
    exact Relation.ReflTransGen.mono keep _ _
      ((support_reachable_iff host hostValid root ⟨vertex.val, old⟩).mp
        (hostConnected root ⟨vertex.val, old⟩))
  · let shift (v : ℕ) := host.vertices + v
    have embed : Adjacent probe.edges ≤ Function.onFun (Adjacent output.edges) shift := by
      rintro u v ⟨hne, e, he, ordered⟩
      have newEdge : (shift e.1, shift e.2.1, e.2.2) ∈ output.edges := by
        rw [edges]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨e, he, rfl⟩)))
      refine ⟨fun same => hne (Nat.add_left_cancel same), _, newEdge, ?_⟩
      rcases ordered with forward | reverse
      · exact Or.inl ⟨congrArg shift forward.1, congrArg shift forward.2⟩
      · exact Or.inr ⟨congrArg shift reverse.1, congrArg shift reverse.2⟩
    have bridgeMem : (root.val, shift probeRoot.val, bridge.val) ∈ output.edges := by
      rw [edges]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_self))
    have reachBridge : Reach output.edges root.val (shift probeRoot.val) :=
      edge_reach _ _ bridgeMem
    have outputCount : output.vertices = host.vertices + probe.vertices := rfl
    let probeVertex : Fin probe.vertices := ⟨vertex.val - host.vertices, by have := vertex.isLt; omega⟩
    have reachProbe : Reach probe.edges probeRoot.val probeVertex.val :=
      (support_reachable_iff probe valid probeRoot probeVertex).mp (probeConnected probeRoot probeVertex)
    have reachShifted : Reach output.edges (shift probeRoot.val) (shift probeVertex.val) :=
      Relation.ReflTransGen.lift shift embed _ _ reachProbe
    have read : shift probeVertex.val = vertex.val := Nat.add_sub_cancel' (Nat.le_of_not_gt old)
    rw [← read]
    exact reachBridge.trans reachShifted

end SymPlGH.IsingAmbient
