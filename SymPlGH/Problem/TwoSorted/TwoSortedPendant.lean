module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import PlanarHom.RootedSinglePendant
public import PlanarHom.RootedCodeSemantics
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import SymPlGH.Problem.TwoSorted.TwoSortedSwap

/-!
# Typed pendant attachments for rectangular planar GH

A leaf on the right shore contributes a row sum of the rectangular
interaction table; a leaf on the left contributes a column sum. The
plane graph proof compiles the left attachment through the single-pendant
planar graph operation and transports the embedding back to the typed
two-shore graph.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open PlanarCounting.Statement
set_option backward.isDefEq.respectTransparency false

private theorem graph_eq_of_incidence {V E : Type}
    {G H : PlanarCounting.Statement.MultiGraph V E}
    (hs : G.src = H.src) (hd : G.dst = H.dst) : G = H := by
  cases G with
  | mk srcG dstG =>
    cases H with
    | mk srcH dstH =>
      cases hs
      cases hd
      rfl

private theorem plane_of_code_eq
    {G H : PlanarCounting.Statement.GraphCode} (heq : G = H)
    (hG : G.Valid) (hH : H.Valid)
    (hp : (G.toGraph hG).IsPlane) :
    (H.toGraph hH).IsPlane := by
  cases heq
  exact hp

/-- Append one new right-shore leaf at an original left vertex. -/
def GraphCode.attachLeftLeaf (g : GraphCode) (root : Fin g.leftVertices) :
    GraphCode where
  leftVertices := g.leftVertices
  rightVertices := g.rightVertices + 1
  edges := g.edges ++ [(root.val, g.rightVertices)]

/-- A graph code is valid exactly when every edge has a left endpoint below the left count and a
    right endpoint below the right count. -/
theorem GraphCode.valid_iff_mem (g : GraphCode) :
    g.Valid ↔ ∀ edge ∈ g.edges,
      edge.1 < g.leftVertices ∧ edge.2 < g.rightVertices := by
  simpa only [GraphCode.Valid] using
    (List.forall_mem_iff_get (l := g.edges)
      (p := fun edge : ℕ × ℕ =>
        edge.1 < g.leftVertices ∧ edge.2 < g.rightVertices)).symm

/-- Attaching a leaf keeps the code valid. -/
theorem GraphCode.attachLeftLeaf_valid (g : GraphCode)
    (hg : g.Valid) (root : Fin g.leftVertices) :
    (g.attachLeftLeaf root).Valid := by
  rw [GraphCode.valid_iff_mem]
  intro edge he
  rcases List.mem_append.mp he with hold | hnew
  · have h := (g.valid_iff_mem.mp hg) edge hold
    exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩
  · have h : edge = (root.val, g.rightVertices) := by
      simpa only [List.mem_singleton] using hnew
    subst edge
    exact ⟨root.isLt, Nat.lt_succ_self _⟩

/-- Attaching a leaf is the ordinary pendant attachment. -/
theorem GraphCode.attachLeftLeaf_toOrdinaryCode
    (g : GraphCode) (root : Fin g.leftVertices) :
    (g.attachLeftLeaf root).toOrdinaryCode =
      PlanarCounting.Statement.GraphCode.ofPlanarHomCode
        ((PlanarHom.RootedCodeMachines.attach
          PlanarHom.RootedGraph.singlePendant 0
          (root.val, g.toOrdinaryCode.toPlanarHomMixedCode)).underlying) := by
  simp [GraphCode.attachLeftLeaf, GraphCode.toOrdinaryCode,
    PlanarHom.RootedCodeMachines.attach,
    PlanarHom.RootedCodeMachines.newEdges,
    PlanarHom.RootedCodeMachines.endpoint,
    PlanarHom.RootedGraph.singlePendant,
    PlanarHom.Complexity.MixedCode.underlying,
    PlanarCounting.Statement.GraphCode.ofPlanarHomCode,
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    List.map_append, Nat.add_assoc]

/-- The ordinary graph of a valid graph code is the relabelled two-sorted graph. -/
theorem GraphCode.toOrdinaryGraph_eq_relabel
    (g : GraphCode) (h : g.Valid) :
    g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h) =
      (g.toGraph h).relabel finSumFinEquiv g.edgeEquiv := by
  apply graph_eq_of_incidence
  · funext e
    have hs := g.toOrdinaryCode_src h (g.edgeEquiv.symm e)
    simpa [GraphCode.numberedGraph,
      PlanarCounting.Statement.MultiGraph.relabel] using hs
  · funext e
    have hd := g.toOrdinaryCode_dst h (g.edgeEquiv.symm e)
    simpa [GraphCode.numberedGraph,
      PlanarCounting.Statement.MultiGraph.relabel] using hd

/-- The ordinary code of a graph code is plane exactly when the graph code is. -/
theorem GraphCode.toOrdinaryCode_isPlane_iff
    (g : GraphCode) (h : g.Valid) :
    (g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).IsPlane ↔
      (g.toGraph h).IsPlane := by
  rw [g.toOrdinaryGraph_eq_relabel h]
  constructor
  · intro hp
    exact PlanarCounting.Statement.MultiGraph.IsPlane.of_relabel
      finSumFinEquiv g.edgeEquiv hp
  · intro hp
    exact hp.relabel finSumFinEquiv g.edgeEquiv

/-- Attaching a leaf keeps the graph plane. -/
theorem PlaneInput.attachLeftLeaf_plane (input : PlaneInput)
    (root : Fin input.val.leftVertices) :
    ∃ h : (input.val.attachLeftLeaf root).Valid,
      ((input.val.attachLeftLeaf root).toGraph h).IsPlane := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let hAttached : (g.attachLeftLeaf root).Valid :=
    g.attachLeftLeaf_valid h root
  let ordinary := input.toOrdinaryInput
  let mixed := ordinary.val.toPlanarHomMixedCode
  have hMixed : mixed.PlanarValid 1 0 :=
    ordinary.to_planar_hom_mixed_planar_valid
  have hRoot : root.val < mixed.vertices := by
    change root.val < g.leftVertices + g.rightVertices
    exact lt_of_lt_of_le root.isLt (Nat.le_add_right _ _)
  have hCompiled :
      (PlanarHom.RootedCodeMachines.attach
        PlanarHom.RootedGraph.singlePendant 0 (root.val, mixed)).PlanarValid 1 0 :=
    PlanarHom.RootedCodeMachines.attach_planarValid
      PlanarHom.RootedGraph.singlePendant
      PlanarHom.RootedGraph.singlePendant_planar 0 mixed hMixed
      ⟨root.val, hRoot⟩ (by decide)
  let publicAttached : PlaneGraphInput :=
    PlaneGraphInput.ofPlanarHomMixedInput
      ⟨PlanarHom.RootedCodeMachines.attach
        PlanarHom.RootedGraph.singlePendant 0 (root.val, mixed),
        hCompiled⟩
  have hCode : publicAttached.val = (g.attachLeftLeaf root).toOrdinaryCode :=
    (g.attachLeftLeaf_toOrdinaryCode root).symm
  obtain ⟨hOrd, hPlane⟩ := publicAttached.property
  have hOrdPlane :
      ((g.attachLeftLeaf root).toOrdinaryCode.toGraph
        ((g.attachLeftLeaf root).toOrdinaryCode_valid hAttached)).IsPlane := by
    exact plane_of_code_eq hCode hOrd
      ((g.attachLeftLeaf root).toOrdinaryCode_valid hAttached) hPlane
  exact ⟨hAttached,
    ((g.attachLeftLeaf root).toOrdinaryCode_isPlane_iff hAttached).mp hOrdPlane⟩

/-- The typed plane graph after one left-shore pendant attachment. -/
noncomputable def PlaneInput.attachLeftLeaf
    (input : PlaneInput) (root : Fin input.val.leftVertices) :
    PlaneInput :=
  ⟨input.val.attachLeftLeaf root, input.attachLeftLeaf_plane root⟩

/-- Total evaluation of one typed edge occurrence. -/
noncomputable def GraphCode.edgeWeight {L R K : Type}
    [One K] (g : GraphCode) (B : L → R → K)
    (σL : Fin g.leftVertices → L) (σR : Fin g.rightVertices → R)
    (edge : ℕ × ℕ) : K :=
  if h : edge.1 < g.leftVertices ∧ edge.2 < g.rightVertices then
    B (σL ⟨edge.1, h.1⟩) (σR ⟨edge.2, h.2⟩)
  else 1

end SymPlGH.TwoSorted
