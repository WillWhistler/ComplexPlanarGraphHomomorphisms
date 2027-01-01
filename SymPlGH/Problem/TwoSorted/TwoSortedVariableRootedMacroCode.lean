module

public import SymPlGH.Problem.TwoSorted.TwoSortedRootedMacroCode
public import PlanarHom.EdgeSubstitutionAllocation

/-!
# Bipartite rooted attachments with different edge counts

The private vertex blocks have fixed widths. Each root contributes
its own list of edge occurrences, including the empty list. The old
vertices and edges retain their original numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

/-- A rooted macro with the given private vertex counts and its own edge count. -/
abbrev VariableRootedBipartiteMacro (same opposite : ℕ) :=
  Σ edgeCount, RootedBipartiteMacro same opposite edgeCount

namespace GraphCode

variable (g : GraphCode) {same opposite : ℕ}
  (left : Fin g.leftVertices → VariableRootedBipartiteMacro same opposite)
  (right : Fin g.rightVertices → VariableRootedBipartiteMacro same opposite)

/-- The occurrences contributed by one left root, in local order. -/
abbrev variableLeftMacroRow (root : Fin g.leftVertices) : List (ℕ × ℕ) :=
  List.ofFn (g.leftMacroEdge same opposite (left root).1 root (left root).2)

/-- The occurrences contributed by one right root, in local order. -/
abbrev variableRightMacroRow (root : Fin g.rightVertices) : List (ℕ × ℕ) :=
  List.ofFn (g.rightMacroEdge same opposite (right root).1 root (right root).2)

/-- Number the edge lists in root order while retaining the old edge prefix. -/
def attachVariableMacroFamilies : GraphCode where
  leftVertices := g.macroLeftVertices same opposite
  rightVertices := g.macroRightVertices same opposite
  edges := g.edges ++
    ((List.ofFn (g.variableLeftMacroRow left)).flatten ++
      (List.ofFn (g.variableRightMacroRow right)).flatten)

/-- Attaching variable macros keeps the old edges as a prefix. -/
@[simp] theorem attachVariableMacroFamilies_oldPrefix :
    (g.attachVariableMacroFamilies left right).edges.take g.edges.length = g.edges := by
  simp [attachVariableMacroFamilies]

/-- Attaching variable macro families keeps a graph code valid. -/
theorem attachVariableMacroFamilies_valid (hg : g.Valid) :
    (g.attachVariableMacroFamilies left right).Valid := by
  rw [GraphCode.valid_iff_mem]
  intro edge hmem
  change edge ∈ g.edges ++ ((List.ofFn (g.variableLeftMacroRow left)).flatten ++
    (List.ofFn (g.variableRightMacroRow right)).flatten) at hmem
  rcases List.mem_append.mp hmem with hold | hnew
  · have h := ((GraphCode.valid_iff_mem g).mp hg) edge hold
    exact ⟨by dsimp [attachVariableMacroFamilies, macroLeftVertices]; omega,
      by dsimp [attachVariableMacroFamilies, macroRightVertices]; omega⟩
  rcases List.mem_append.mp hnew with hleft | hright
  · obtain ⟨row, hrow, hedge⟩ := List.mem_flatten.mp hleft
    obtain ⟨root, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hedge
    exact g.leftMacroEdge_valid same opposite _ root _ e
  · obtain ⟨row, hrow, hedge⟩ := List.mem_flatten.mp hright
    obtain ⟨root, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hedge
    exact g.rightMacroEdge_valid same opposite _ root _ e

/-- The macro chosen at each old vertex, oriented from left to right. -/
def variableMacroAt :
    Fin g.leftVertices ⊕ Fin g.rightVertices →
      VariableRootedBipartiteMacro same opposite :=
  Sum.elim left right

/-- The rooted macro graph at a base vertex. -/
def variableMacroRooted (v : Fin g.leftVertices ⊕ Fin g.rightVertices) :
    PlanarHom.RootedGraph (Fin same ⊕ Fin opposite)
      (Fin (g.variableMacroAt left right v).1) :=
  match v with
  | .inl i => (left i).2.toLeftRootedGraph
  | .inr j => (right j).2.toRightRootedGraph

/-- The base graph with the rooted macros attached at all vertices. -/
def variableMacroFamilyGraph (hg : g.Valid) :=
  (toPlanarHomGraph (g.toGraph hg)).attachFamily id (g.variableMacroRooted left right)

end GraphCode

def TwoSortedVariableRootedMacroCode.appendIndexEquiv {α : Type*} (a b : List α) :
    Fin a.length ⊕ Fin b.length ≃ Fin (a ++ b).length :=
  finSumFinEquiv.trans (finCongr (List.length_append (as := a) (bs := b)).symm)
open TwoSortedVariableRootedMacroCode

private theorem get_appendIndexEquiv_left {α : Type*} (a b : List α) (i : Fin a.length) :
    (a ++ b).get (appendIndexEquiv a b (.inl i)) = a.get i := by
  simp [appendIndexEquiv, List.get_eq_getElem, List.getElem_append_left]

private theorem get_appendIndexEquiv_right {α : Type*} (a b : List α) (i : Fin b.length) :
    (a ++ b).get (appendIndexEquiv a b (.inr i)) = b.get i := by
  simp [appendIndexEquiv, List.get_eq_getElem, List.getElem_append_right]

def macroRowIndexEquiv {n : ℕ} (sizes : Fin n → ℕ)
    (edge : (i : Fin n) → Fin (sizes i) → ℕ × ℕ) :
    (Σ i : Fin n, Fin (sizes i)) ≃
      Fin (List.ofFn (fun i => List.ofFn (edge i))).flatten.length :=
  (Equiv.sigmaCongrRight (fun i => finCongr (List.length_ofFn (f := edge i)).symm)).trans
    (PlanarHom.EdgeSubstitution.ofFnBlockEquiv (fun i => List.ofFn (edge i)))

private theorem get_macroRowIndexEquiv {n : ℕ} (sizes : Fin n → ℕ)
    (edge : (i : Fin n) → Fin (sizes i) → ℕ × ℕ)
    (i : Fin n) (j : Fin (sizes i)) :
    (List.ofFn (fun i => List.ofFn (edge i))).flatten.get
        (macroRowIndexEquiv sizes edge ⟨i, j⟩) = edge i j := by
  simp only [macroRowIndexEquiv, Equiv.trans_apply, PlanarHom.EdgeSubstitution.get_ofFnBlockEquiv]
  simp [Equiv.sigmaCongrRight, List.get_eq_getElem]
  rfl

namespace GraphCode

variable (g : GraphCode) {same opposite : ℕ}
  (left : Fin g.leftVertices → VariableRootedBipartiteMacro same opposite)
  (right : Fin g.rightVertices → VariableRootedBipartiteMacro same opposite)

/-- Number each occurrence by its old index or its root and local index. -/
def variableMacroEdgeEquiv :
    (Fin g.edges.length ⊕
      (Σ v : Fin g.leftVertices ⊕ Fin g.rightVertices,
        Fin (g.variableMacroAt left right v).1)) ≃
      Fin (g.attachVariableMacroFamilies left right).edges.length :=
  Equiv.sumCongr (Equiv.refl _)
    (((Equiv.sumSigmaDistrib (fun v => Fin (g.variableMacroAt left right v).1)).trans
      (Equiv.sumCongr
        (macroRowIndexEquiv (fun i => (left i).1)
          (fun i => g.leftMacroEdge same opposite (left i).1 i (left i).2))
        (macroRowIndexEquiv (fun i => (right i).1)
          (fun i => g.rightMacroEdge same opposite (right i).1 i (right i).2)))).trans
      (appendIndexEquiv _ _)) |>.trans (appendIndexEquiv _ _)

/-- Old edges are read unchanged. -/
@[simp] theorem attachVariableMacroFamilies_get_old (edge : Fin g.edges.length) :
    (g.attachVariableMacroFamilies left right).edges.get
        (g.variableMacroEdgeEquiv left right (.inl edge)) = g.edges.get edge := by
  exact get_appendIndexEquiv_left _ _ _

/-- Left macro edges are read from the left macros. -/
@[simp] theorem attachVariableMacroFamilies_get_left (root : Fin g.leftVertices)
    (edge : Fin (left root).1) :
    (g.attachVariableMacroFamilies left right).edges.get
        (g.variableMacroEdgeEquiv left right (.inr ⟨.inl root, edge⟩)) =
      g.leftMacroEdge same opposite (left root).1 root (left root).2 edge := by
  let l := (List.ofFn (g.variableLeftMacroRow left)).flatten
  let r := (List.ofFn (g.variableRightMacroRow right)).flatten
  change (g.edges ++ (l ++ r)).get (appendIndexEquiv g.edges (l ++ r) (.inr
    (appendIndexEquiv l r (.inl (macroRowIndexEquiv _ _ ⟨root, edge⟩))))) = _
  rw [get_appendIndexEquiv_right, get_appendIndexEquiv_left]
  exact get_macroRowIndexEquiv (fun i => (left i).1)
    (fun i => g.leftMacroEdge same opposite (left i).1 i (left i).2) root edge

/-- Right macro edges are read from the right macros. -/
@[simp] theorem attachVariableMacroFamilies_get_right (root : Fin g.rightVertices)
    (edge : Fin (right root).1) :
    (g.attachVariableMacroFamilies left right).edges.get
        (g.variableMacroEdgeEquiv left right (.inr ⟨.inr root, edge⟩)) =
      g.rightMacroEdge same opposite (right root).1 root (right root).2 edge := by
  let l := (List.ofFn (g.variableLeftMacroRow left)).flatten
  let r := (List.ofFn (g.variableRightMacroRow right)).flatten
  change (g.edges ++ (l ++ r)).get (appendIndexEquiv g.edges (l ++ r) (.inr
    (appendIndexEquiv l r (.inr (macroRowIndexEquiv _ _ ⟨root, edge⟩))))) = _
  rw [get_appendIndexEquiv_right, get_appendIndexEquiv_right]
  exact get_macroRowIndexEquiv (fun i => (right i).1)
    (fun i => g.rightMacroEdge same opposite (right i).1 i (right i).2) root edge

set_option backward.isDefEq.respectTransparency false in
/-- The variable-length edge list has exactly the physical rooted incidences. -/
def variableMacroIncidenceEquiv (hg : g.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (g.variableMacroFamilyGraph left right hg)
      (toPlanarHomGraph ((g.attachVariableMacroFamilies left right).toGraph
        (g.attachVariableMacroFamilies_valid left right hg))) where
  vertex := g.macroVertexEquiv same opposite
  edge := g.variableMacroEdgeEquiv left right
  src_eq := by
    rintro (edge | ⟨(root | root), edge⟩)
    · simp only [variableMacroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachVariableMacroFamilies_get_old]
      simp only [Sum.elim_inl]
      exact (g.macroVertexEquiv_oldLeft same opposite
        ⟨(g.edges.get edge).1, (hg edge).1⟩).symm
    · cases h : (left root).2.sameEnd edge with
      | none =>
        simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toLeftRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachVariableMacroFamilies_get_left]
        simp [GraphCode.leftMacroEdge, h]
        exact (g.macroVertexEquiv_oldLeft same opposite root).symm
      | some site =>
        simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toLeftRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachVariableMacroFamilies_get_left]
        simp [GraphCode.leftMacroEdge, h]
        exact (g.macroVertexEquiv_leftSame same opposite root site).symm
    · simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
        PlanarHom.MultiGraph.attachFamilyVertex,
        RootedBipartiteMacro.toRightRootedGraph,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachVariableMacroFamilies_get_right]
      simp [GraphCode.rightMacroEdge]
      exact (g.macroVertexEquiv_rightOpposite same opposite root
        ((right root).2.oppositeEnd edge)).symm
  dst_eq := by
    rintro (edge | ⟨(root | root), edge⟩)
    · simp only [variableMacroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachVariableMacroFamilies_get_old]
      exact (g.macroVertexEquiv_oldRight same opposite
        ⟨(g.edges.get edge).2, (hg edge).2⟩).symm
    · simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
        PlanarHom.MultiGraph.attachFamilyVertex,
        RootedBipartiteMacro.toLeftRootedGraph,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachVariableMacroFamilies_get_left]
      simp [GraphCode.leftMacroEdge]
      exact (g.macroVertexEquiv_leftOpposite same opposite root
        ((left root).2.oppositeEnd edge)).symm
    · cases h : (right root).2.sameEnd edge with
      | none =>
        simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toRightRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachVariableMacroFamilies_get_right]
        simp [GraphCode.rightMacroEdge, h]
        exact (g.macroVertexEquiv_oldRight same opposite root).symm
      | some site =>
        simp only [variableMacroFamilyGraph, variableMacroRooted, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toRightRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachVariableMacroFamilies_get_right]
        simp [GraphCode.rightMacroEdge, h]
        exact (g.macroVertexEquiv_rightSame same opposite root site).symm


/-- Each private block is attached at just one old root. -/
theorem attachVariableMacroFamilies_plane (hg : g.Valid)
    (hplane : (g.toGraph hg).IsPlane)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar) :
    ∃ hv : (g.attachVariableMacroFamilies left right).Valid,
      ((g.attachVariableMacroFamilies left right).toGraph hv).IsPlane := by
  have hG := toPlanarHomGraph_planar hplane
  have hH : ∀ root, (g.variableMacroRooted left right root).Planar := by
    rintro (i | i)
    · exact hleft i
    · exact hright i
  exact ⟨g.attachVariableMacroFamilies_valid left right hg, fromPlanarHomGraph_isPlane
    ((g.variableMacroIncidenceEquiv left right hg).planar_iff.mp (hG.attachFamily id _ hH))⟩

end GraphCode

/-- The public plane input keeps both old shores and attaches each selected macro. -/
def PlaneInput.attachVariableMacroFamilies (input : PlaneInput) {same opposite : ℕ}
    (left : Fin input.val.leftVertices → VariableRootedBipartiteMacro same opposite)
    (right : Fin input.val.rightVertices → VariableRootedBipartiteMacro same opposite)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar) : PlaneInput :=
  ⟨input.val.attachVariableMacroFamilies left right,
    input.val.attachVariableMacroFamilies_plane left right (Classical.choose input.property)
      (Classical.choose_spec input.property) hleft hright⟩

end SymPlGH.TwoSorted
