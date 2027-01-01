module

public import SymPlGH.Problem.TwoSorted.TwoSortedPendant
public import PlanarHom.FisherRootedFamily
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import Mathlib.Tactic

/-!
# Numbering fixed bipartite rooted attachments

Each rooted macro has `same` private vertices on the root's shore and
`opposite` private vertices on the other shore. Its edges run from the
root or one same-shore vertex to an opposite-shore vertex. The source
graph keeps its old vertex numbers and its old edge row as a prefix.
The two families of private vertices occupy disjoint, explicit blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

/-- An edge list for a bipartite gadget attached at a single root. -/
structure RootedBipartiteMacro (same opposite edgeCount : ℕ) where
  sameEnd : Fin edgeCount → Option (Fin same)
  oppositeEnd : Fin edgeCount → Fin opposite

namespace RootedBipartiteMacro

/-- A root on the left shore reads every macro edge left to right. -/
def toLeftRootedGraph {same opposite edgeCount : ℕ}
    (M : RootedBipartiteMacro same opposite edgeCount) :
    PlanarHom.RootedGraph (Fin same ⊕ Fin opposite) (Fin edgeCount) where
  src e := match M.sameEnd e with
    | none => .inl PUnit.unit
    | some j => .inr (.inl j)
  dst e := .inr (.inr (M.oppositeEnd e))

/-- A root on the right shore reads every macro edge left to right. -/
def toRightRootedGraph {same opposite edgeCount : ℕ}
    (M : RootedBipartiteMacro same opposite edgeCount) :
    PlanarHom.RootedGraph (Fin same ⊕ Fin opposite) (Fin edgeCount) where
  src e := .inr (.inr (M.oppositeEnd e))
  dst e := match M.sameEnd e with
    | none => .inl PUnit.unit
    | some j => .inr (.inl j)

end RootedBipartiteMacro

private theorem blockOffset_lt {i n width slot : ℕ}
    (hi : i < n) (hslot : slot < width) :
    i * width + slot < n * width := by
  calc
    i * width + slot < i * width + width :=
      Nat.add_lt_add_left hslot _
    _ = (i + 1) * width := by ring
    _ ≤ n * width :=
      Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)

/-- Counts after one fixed-size macro is attached at every old vertex. -/
def GraphCode.macroLeftVertices (g : GraphCode) (same opposite : ℕ) : ℕ :=
  g.leftVertices + g.leftVertices * same + g.rightVertices * opposite

/-- The number of right vertices after attaching the macros: the right vertices, `opposite` per
    left vertex and `same` per right vertex. -/
def GraphCode.macroRightVertices (g : GraphCode) (same opposite : ℕ) : ℕ :=
  g.rightVertices + g.leftVertices * opposite + g.rightVertices * same

/-- Private same-shore vertices of a left-rooted macro. -/
def GraphCode.leftMacroSame (g : GraphCode) (same _opposite : ℕ)
    (root : Fin g.leftVertices) (site : Fin same) : ℕ :=
  g.leftVertices + root.val * same + site.val

/-- Private opposite-shore vertices of a left-rooted macro. -/
def GraphCode.leftMacroOpposite (g : GraphCode) (_same opposite : ℕ)
    (root : Fin g.leftVertices) (site : Fin opposite) : ℕ :=
  g.rightVertices + root.val * opposite + site.val

/-- Private same-shore vertices of a right-rooted macro. -/
def GraphCode.rightMacroSame (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.rightVertices) (site : Fin same) : ℕ :=
  g.rightVertices + g.leftVertices * opposite + root.val * same + site.val

/-- Private opposite-shore vertices of a right-rooted macro. -/
def GraphCode.rightMacroOpposite (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.rightVertices) (site : Fin opposite) : ℕ :=
  g.leftVertices + g.leftVertices * same + root.val * opposite + site.val

/-- A same-side macro site of a left root is a valid left vertex of the macro graph. -/
theorem GraphCode.leftMacroSame_lt (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.leftVertices) (site : Fin same) :
    g.leftMacroSame same opposite root site <
      g.macroLeftVertices same opposite := by
  have h := blockOffset_lt root.isLt site.isLt
  dsimp [leftMacroSame, macroLeftVertices]
  omega

/-- An opposite-side macro site of a left root is a valid right vertex of the macro graph. -/
theorem GraphCode.leftMacroOpposite_lt (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.leftVertices) (site : Fin opposite) :
    g.leftMacroOpposite same opposite root site <
      g.macroRightVertices same opposite := by
  have h := blockOffset_lt root.isLt site.isLt
  dsimp [leftMacroOpposite, macroRightVertices]
  omega

/-- A same-side macro site of a right root is a valid right vertex of the macro graph. -/
theorem GraphCode.rightMacroSame_lt (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.rightVertices) (site : Fin same) :
    g.rightMacroSame same opposite root site <
      g.macroRightVertices same opposite := by
  have h := blockOffset_lt root.isLt site.isLt
  dsimp [rightMacroSame, macroRightVertices]
  omega

/-- An opposite-side macro site of a right root is a valid left vertex of the macro graph. -/
theorem GraphCode.rightMacroOpposite_lt (g : GraphCode) (same opposite : ℕ)
    (root : Fin g.rightVertices) (site : Fin opposite) :
    g.rightMacroOpposite same opposite root site <
      g.macroLeftVertices same opposite := by
  have h := blockOffset_lt root.isLt site.isLt
  dsimp [rightMacroOpposite, macroLeftVertices]
  omega

/-- One left-rooted edge in the final two-shore numbering. -/
def GraphCode.leftMacroEdge (g : GraphCode) (same opposite edgeCount : ℕ)
    (root : Fin g.leftVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) : ℕ × ℕ :=
  (match M.sameEnd edge with
    | none => root.val
    | some site => g.leftMacroSame same opposite root site,
   g.leftMacroOpposite same opposite root (M.oppositeEnd edge))

/-- Every macro edge at a left root has valid endpoints. -/
theorem GraphCode.leftMacroEdge_valid (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (root : Fin g.leftVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    (g.leftMacroEdge same opposite edgeCount root M edge).1 <
        g.macroLeftVertices same opposite ∧
    (g.leftMacroEdge same opposite edgeCount root M edge).2 <
        g.macroRightVertices same opposite := by
  constructor
  · cases h : M.sameEnd edge with
    | none =>
        have hr : root.val < g.macroLeftVertices same opposite := by
          dsimp [macroLeftVertices]
          omega
        simpa [leftMacroEdge, h] using hr
    | some site =>
        simpa [leftMacroEdge, h] using
          g.leftMacroSame_lt same opposite root site
  · simpa [leftMacroEdge] using
      g.leftMacroOpposite_lt same opposite root (M.oppositeEnd edge)

/-- One right-rooted edge in the final two-shore numbering. -/
def GraphCode.rightMacroEdge (g : GraphCode) (same opposite edgeCount : ℕ)
    (root : Fin g.rightVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) : ℕ × ℕ :=
  (g.rightMacroOpposite same opposite root (M.oppositeEnd edge),
   match M.sameEnd edge with
    | none => root.val
    | some site => g.rightMacroSame same opposite root site)

/-- Every macro edge at a right root has valid endpoints. -/
theorem GraphCode.rightMacroEdge_valid (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (root : Fin g.rightVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    (g.rightMacroEdge same opposite edgeCount root M edge).1 <
        g.macroLeftVertices same opposite ∧
    (g.rightMacroEdge same opposite edgeCount root M edge).2 <
        g.macroRightVertices same opposite := by
  constructor
  · simpa [rightMacroEdge] using
      g.rightMacroOpposite_lt same opposite root (M.oppositeEnd edge)
  · cases h : M.sameEnd edge with
    | none =>
        have hr : root.val < g.macroRightVertices same opposite := by
          dsimp [macroRightVertices]
          omega
        simpa [rightMacroEdge, h] using hr
    | some site =>
        simpa [rightMacroEdge, h] using
          g.rightMacroSame_lt same opposite root site

/-- Concatenate the fixed-size left macro blocks in old vertex order. -/
def GraphCode.leftMacroEdges (g : GraphCode) (same opposite edgeCount : ℕ)
    (M : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount) :
    List (ℕ × ℕ) :=
  List.ofFn (fun index : Fin (g.leftVertices * edgeCount) =>
    let pair := finProdFinEquiv.symm index
    g.leftMacroEdge same opposite edgeCount pair.1 (M pair.1) pair.2)

/-- The left macro edges have `edgeCount` edges per left vertex. -/
@[simp] theorem GraphCode.leftMacroEdges_length (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount) :
    (g.leftMacroEdges same opposite edgeCount M).length =
      g.leftVertices * edgeCount := by
  simp [leftMacroEdges]

/-- The left macro edges are indexed by root and local edge. -/
@[simp] theorem GraphCode.leftMacroEdges_get (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.leftVertices) (edge : Fin edgeCount) :
    (g.leftMacroEdges same opposite edgeCount M).get
      (Fin.cast (g.leftMacroEdges_length same opposite edgeCount M).symm
        (finProdFinEquiv (root, edge))) =
      g.leftMacroEdge same opposite edgeCount root (M root) edge := by
  simp only [leftMacroEdges, List.get_ofFn]
  change g.leftMacroEdge same opposite edgeCount
    (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).1
    (M (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).2 = _
  simp

/-- The left macro edges are the macro edges of each left root in order. -/
theorem GraphCode.leftMacroEdges_eq_flatten (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount) :
    g.leftMacroEdges same opposite edgeCount M =
      (List.ofFn (fun root : Fin g.leftVertices =>
        List.ofFn (fun edge : Fin edgeCount =>
          g.leftMacroEdge same opposite edgeCount root (M root) edge))).flatten := by
  unfold leftMacroEdges
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext root
  apply List.ofFn_inj.mpr
  funext edge
  have hp : finProdFinEquiv.symm
      ⟨root.val * edgeCount + edge.val, blockOffset_lt root.isLt edge.isLt⟩ =
      (root, edge) := by
    have hidx :
        (⟨root.val * edgeCount + edge.val,
          blockOffset_lt root.isLt edge.isLt⟩ :
            Fin (g.leftVertices * edgeCount)) =
          finProdFinEquiv (root, edge) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    rw [hidx, Equiv.symm_apply_apply]
  simp only [hp]

/-- Left macro edges have valid endpoints. -/
theorem GraphCode.leftMacroEdges_valid (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (edge : ℕ × ℕ) (h : edge ∈ g.leftMacroEdges same opposite edgeCount M) :
    edge.1 < g.macroLeftVertices same opposite ∧
      edge.2 < g.macroRightVertices same opposite := by
  simp only [leftMacroEdges] at h
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp h
  let pair := finProdFinEquiv.symm index
  exact g.leftMacroEdge_valid same opposite edgeCount pair.1 (M pair.1) pair.2

/-- Concatenate the fixed-size right macro blocks in old vertex order. -/
def GraphCode.rightMacroEdges (g : GraphCode) (same opposite edgeCount : ℕ)
    (M : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    List (ℕ × ℕ) :=
  List.ofFn (fun index : Fin (g.rightVertices * edgeCount) =>
    let pair := finProdFinEquiv.symm index
    g.rightMacroEdge same opposite edgeCount pair.1 (M pair.1) pair.2)

/-- The right macro edges have `edgeCount` edges per right vertex. -/
@[simp] theorem GraphCode.rightMacroEdges_length (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    (g.rightMacroEdges same opposite edgeCount M).length =
      g.rightVertices * edgeCount := by
  simp [rightMacroEdges]

/-- The right macro edges are indexed by root and local edge. -/
@[simp] theorem GraphCode.rightMacroEdges_get (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.rightVertices) (edge : Fin edgeCount) :
    (g.rightMacroEdges same opposite edgeCount M).get
      (Fin.cast (g.rightMacroEdges_length same opposite edgeCount M).symm
        (finProdFinEquiv (root, edge))) =
      g.rightMacroEdge same opposite edgeCount root (M root) edge := by
  simp only [rightMacroEdges, List.get_ofFn]
  change g.rightMacroEdge same opposite edgeCount
    (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).1
    (M (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (root, edge))).2 = _
  simp

/-- The right macro edges are the macro edges of each right root in order. -/
theorem GraphCode.rightMacroEdges_eq_flatten (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    g.rightMacroEdges same opposite edgeCount M =
      (List.ofFn (fun root : Fin g.rightVertices =>
        List.ofFn (fun edge : Fin edgeCount =>
          g.rightMacroEdge same opposite edgeCount root (M root) edge))).flatten := by
  unfold rightMacroEdges
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext root
  apply List.ofFn_inj.mpr
  funext edge
  have hp : finProdFinEquiv.symm
      ⟨root.val * edgeCount + edge.val, blockOffset_lt root.isLt edge.isLt⟩ =
      (root, edge) := by
    have hidx :
        (⟨root.val * edgeCount + edge.val,
          blockOffset_lt root.isLt edge.isLt⟩ :
            Fin (g.rightVertices * edgeCount)) =
          finProdFinEquiv (root, edge) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    rw [hidx, Equiv.symm_apply_apply]
  simp only [hp]

/-- Right macro edges have valid endpoints. -/
theorem GraphCode.rightMacroEdges_valid (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (M : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (edge : ℕ × ℕ) (h : edge ∈ g.rightMacroEdges same opposite edgeCount M) :
    edge.1 < g.macroLeftVertices same opposite ∧
      edge.2 < g.macroRightVertices same opposite := by
  simp only [rightMacroEdges] at h
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp h
  let pair := finProdFinEquiv.symm index
  exact g.rightMacroEdge_valid same opposite edgeCount pair.1 (M pair.1) pair.2

/-- The old edge row is retained exactly as the initial segment. -/
def GraphCode.attachMacroFamilies (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    GraphCode where
  leftVertices := g.macroLeftVertices same opposite
  rightVertices := g.macroRightVertices same opposite
  edges := g.edges ++
    g.leftMacroEdges same opposite edgeCount ML ++
    g.rightMacroEdges same opposite edgeCount MR

/-- Attaching macros keeps the old edges as a prefix. -/
@[simp] theorem GraphCode.attachMacroFamilies_oldPrefix
    (g : GraphCode) (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).edges.take
      g.edges.length = g.edges := by
  simp [attachMacroFamilies]

/-- Attaching macros adds `edgeCount` edges per vertex. -/
@[simp] theorem GraphCode.attachMacroFamilies_edges_length
    (g : GraphCode) (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).edges.length =
      g.edges.length + g.leftVertices * edgeCount +
        g.rightVertices * edgeCount := by
  simp [attachMacroFamilies]
  omega

/-- Every old legal edge and every new macro edge remains within its
declared shore count. -/
theorem GraphCode.attachMacroFamilies_valid
    (g : GraphCode) (hg : g.Valid)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).Valid := by
  rw [GraphCode.valid_iff_mem]
  intro edge hmem
  change edge ∈ g.edges ++
    g.leftMacroEdges same opposite edgeCount ML ++
    g.rightMacroEdges same opposite edgeCount MR at hmem
  rcases List.mem_append.mp hmem with hprior | hright
  · rcases List.mem_append.mp hprior with hold | hleft
    · obtain ⟨hl, hr⟩ := (g.valid_iff_mem.mp hg) edge hold
      exact ⟨by dsimp [attachMacroFamilies, macroLeftVertices]; omega,
        by dsimp [attachMacroFamilies, macroRightVertices]; omega⟩
    · exact g.leftMacroEdges_valid same opposite edgeCount ML edge hleft
  · exact g.rightMacroEdges_valid same opposite edgeCount MR edge hright

def macroVertexShape (left right same opposite : ℕ) :
    ((Fin left ⊕ Fin right) ⊕
      (Σ _ : Fin left ⊕ Fin right, Fin same ⊕ Fin opposite)) ≃
    (((Fin left ⊕ (Fin left × Fin same)) ⊕
      (Fin right × Fin opposite)) ⊕
     ((Fin right ⊕ (Fin left × Fin opposite)) ⊕
      (Fin right × Fin same))) where
  toFun
    | .inl (.inl root) => .inl (.inl (.inl root))
    | .inl (.inr root) => .inr (.inl (.inl root))
    | .inr ⟨.inl root, .inl site⟩ => .inl (.inl (.inr (root, site)))
    | .inr ⟨.inl root, .inr site⟩ => .inr (.inl (.inr (root, site)))
    | .inr ⟨.inr root, .inl site⟩ => .inr (.inr (root, site))
    | .inr ⟨.inr root, .inr site⟩ => .inl (.inr (root, site))
  invFun
    | .inl (.inl (.inl root)) => .inl (.inl root)
    | .inl (.inl (.inr (root, site))) => .inr ⟨.inl root, .inl site⟩
    | .inl (.inr (root, site)) => .inr ⟨.inr root, .inr site⟩
    | .inr (.inl (.inl root)) => .inl (.inr root)
    | .inr (.inl (.inr (root, site))) => .inr ⟨.inl root, .inr site⟩
    | .inr (.inr (root, site)) => .inr ⟨.inr root, .inl site⟩
  left_inv := by
    intro v
    rcases v with (l | r) | ⟨(l | r), (s | o)⟩ <;> rfl
  right_inv := by
    intro v
    rcases v with ((l | ⟨r, s⟩) | ⟨r, o⟩) |
      ((r | ⟨l, o⟩) | ⟨r, s⟩) <;> rfl

def macroLeftBlocks (left right same opposite : ℕ) :
    ((Fin left ⊕ (Fin left × Fin same)) ⊕
      (Fin right × Fin opposite)) ≃
    Fin (left + left * same + right * opposite) :=
  (Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
        finSumFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv

def macroRightBlocks (left right same opposite : ℕ) :
    ((Fin right ⊕ (Fin left × Fin opposite)) ⊕
      (Fin right × Fin same)) ≃
    Fin (right + left * opposite + right * same) :=
  (Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
        finSumFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv

/-- The six vertex blocks are numbered without dropping old isolates.
The first block on each shore contains precisely the original vertices. -/
def GraphCode.macroVertexEquiv (g : GraphCode) (same opposite : ℕ) :
    ((Fin g.leftVertices ⊕ Fin g.rightVertices) ⊕
      (Σ _ : Fin g.leftVertices ⊕ Fin g.rightVertices,
        Fin same ⊕ Fin opposite)) ≃
    (Fin (g.macroLeftVertices same opposite) ⊕
      Fin (g.macroRightVertices same opposite)) :=
  (macroVertexShape g.leftVertices g.rightVertices same opposite).trans
    (Equiv.sumCongr
      (macroLeftBlocks g.leftVertices g.rightVertices same opposite)
      (macroRightBlocks g.leftVertices g.rightVertices same opposite))

/-- The macro vertex equivalence sends an old left vertex to the left vertex with the same index. -/
@[simp] theorem GraphCode.macroVertexEquiv_oldLeft (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.leftVertices) :
    g.macroVertexEquiv same opposite (.inl (.inl root)) =
      .inl ⟨root.val, by simp [macroLeftVertices]; omega⟩ := rfl

/-- The macro vertex equivalence sends an old right vertex to the right vertex with the same index. -/
@[simp] theorem GraphCode.macroVertexEquiv_oldRight (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.rightVertices) :
    g.macroVertexEquiv same opposite (.inl (.inr root)) =
      .inr ⟨root.val, by simp [macroRightVertices]; omega⟩ := rfl

/-- The macro vertex equivalence sends same-shore site `site` of left root `root` to the left
    vertex `leftMacroSame same opposite root site`. -/
@[simp] theorem GraphCode.macroVertexEquiv_leftSame (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.leftVertices) (site : Fin same) :
    g.macroVertexEquiv same opposite (.inr ⟨.inl root, .inl site⟩) =
      .inl ⟨g.leftMacroSame same opposite root site,
        g.leftMacroSame_lt same opposite root site⟩ := by
  apply congrArg Sum.inl
  apply Fin.ext
  change (Fin.castAdd (g.rightVertices * opposite)
    (Fin.natAdd g.leftVertices (finProdFinEquiv (root, site)))).val =
      g.leftMacroSame same opposite root site
  simp [leftMacroSame, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- The macro vertex equivalence sends opposite-shore site `site` of left root `root` to the right
    vertex `leftMacroOpposite same opposite root site`. -/
@[simp] theorem GraphCode.macroVertexEquiv_leftOpposite (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.leftVertices) (site : Fin opposite) :
    g.macroVertexEquiv same opposite (.inr ⟨.inl root, .inr site⟩) =
      .inr ⟨g.leftMacroOpposite same opposite root site,
        g.leftMacroOpposite_lt same opposite root site⟩ := by
  apply congrArg Sum.inr
  apply Fin.ext
  change (Fin.castAdd (g.rightVertices * same)
    (Fin.natAdd g.rightVertices (finProdFinEquiv (root, site)))).val =
      g.leftMacroOpposite same opposite root site
  simp [leftMacroOpposite, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- The macro vertex equivalence sends same-shore site `site` of right root `root` to the right
    vertex `rightMacroSame same opposite root site`. -/
@[simp] theorem GraphCode.macroVertexEquiv_rightSame (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.rightVertices) (site : Fin same) :
    g.macroVertexEquiv same opposite (.inr ⟨.inr root, .inl site⟩) =
      .inr ⟨g.rightMacroSame same opposite root site,
        g.rightMacroSame_lt same opposite root site⟩ := by
  apply congrArg Sum.inr
  apply Fin.ext
  change (Fin.natAdd (g.rightVertices + g.leftVertices * opposite)
    (finProdFinEquiv (root, site))).val =
      g.rightMacroSame same opposite root site
  simp [rightMacroSame, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- The macro vertex equivalence sends opposite-shore site `site` of right root `root` to the left
    vertex `rightMacroOpposite same opposite root site`. -/
@[simp] theorem GraphCode.macroVertexEquiv_rightOpposite (g : GraphCode)
    (same opposite : ℕ) (root : Fin g.rightVertices) (site : Fin opposite) :
    g.macroVertexEquiv same opposite (.inr ⟨.inr root, .inr site⟩) =
      .inl ⟨g.rightMacroOpposite same opposite root site,
        g.rightMacroOpposite_lt same opposite root site⟩ := by
  apply congrArg Sum.inl
  apply Fin.ext
  change (Fin.natAdd (g.leftVertices + g.leftVertices * same)
    (finProdFinEquiv (root, site))).val =
      g.rightMacroOpposite same opposite root site
  simp [rightMacroOpposite, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

def macroEdgeShape (old left right width : ℕ) :
    (Fin old ⊕ (Σ _ : Fin left ⊕ Fin right, Fin width)) ≃
    ((Fin old ⊕ (Fin left × Fin width)) ⊕
      (Fin right × Fin width)) where
  toFun
    | .inl edge => .inl (.inl edge)
    | .inr ⟨.inl root, edge⟩ => .inl (.inr (root, edge))
    | .inr ⟨.inr root, edge⟩ => .inr (root, edge)
  invFun
    | .inl (.inl edge) => .inl edge
    | .inl (.inr (root, edge)) => .inr ⟨.inl root, edge⟩
    | .inr (root, edge) => .inr ⟨.inr root, edge⟩
  left_inv := by
    intro e
    rcases e with e | ⟨(root | root), edge⟩ <;> rfl
  right_inv := by
    intro e
    rcases e with (e | ⟨root, edge⟩) | ⟨root, edge⟩ <;> rfl

/-- Old edges retain their list indices, then macro edges are ordered by
shore, old root number, and local edge number. -/
def GraphCode.macroEdgeEquiv (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    (Fin g.edges.length ⊕
      (Σ _ : Fin g.leftVertices ⊕ Fin g.rightVertices, Fin edgeCount)) ≃
    Fin (g.attachMacroFamilies same opposite edgeCount ML MR).edges.length :=
  ((macroEdgeShape g.edges.length g.leftVertices g.rightVertices edgeCount).trans
      ((Equiv.sumCongr
          (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv)
          finProdFinEquiv).trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
          finSumFinEquiv))).trans
    (finCongr (g.attachMacroFamilies_edges_length same opposite edgeCount ML MR).symm)

/-- Old edges keep their numbers. -/
@[simp] theorem GraphCode.macroEdgeEquiv_val_old (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin g.edges.length) :
    (g.macroEdgeEquiv same opposite edgeCount ML MR (.inl edge)).val = edge.val :=
  rfl

/-- Left macro edges follow the old edges. -/
@[simp] theorem GraphCode.macroEdgeEquiv_val_left (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.leftVertices) (edge : Fin edgeCount) :
    (g.macroEdgeEquiv same opposite edgeCount ML MR
      (.inr ⟨.inl root, edge⟩)).val =
      g.edges.length + root.val * edgeCount + edge.val := by
  simp [macroEdgeEquiv, macroEdgeShape, finProdFinEquiv,
    finSumFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- Right macro edges follow the left macro edges. -/
@[simp] theorem GraphCode.macroEdgeEquiv_val_right (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.rightVertices) (edge : Fin edgeCount) :
    (g.macroEdgeEquiv same opposite edgeCount ML MR
      (.inr ⟨.inr root, edge⟩)).val =
      g.edges.length + g.leftVertices * edgeCount +
        root.val * edgeCount + edge.val := by
  simp [macroEdgeEquiv, macroEdgeShape, finProdFinEquiv,
    finSumFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- Old edges are read unchanged. -/
theorem GraphCode.attachMacroFamilies_get_old (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin g.edges.length) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).edges.get
      (g.macroEdgeEquiv same opposite edgeCount ML MR (.inl edge)) =
        g.edges.get edge := by
  let j : Fin ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
      g.rightMacroEdges same opposite edgeCount MR).length :=
    g.macroEdgeEquiv same opposite edgeCount ML MR (.inl edge)
  have hi : j.val = edge.val := by
    exact g.macroEdgeEquiv_val_old same opposite edgeCount ML MR edge
  change ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
    g.rightMacroEdges same opposite edgeCount MR).get j = g.edges.get edge
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left (by
    simp only [List.length_append, g.leftMacroEdges_length]
    omega)]
  rw [List.getElem_append_left (by omega)]
  simp [hi]

/-- Left macro edges are read from the left macros. -/
theorem GraphCode.attachMacroFamilies_get_left (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.leftVertices) (edge : Fin edgeCount) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).edges.get
      (g.macroEdgeEquiv same opposite edgeCount ML MR
        (.inr ⟨.inl root, edge⟩)) =
      g.leftMacroEdge same opposite edgeCount root (ML root) edge := by
  let j : Fin ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
      g.rightMacroEdges same opposite edgeCount MR).length :=
    g.macroEdgeEquiv same opposite edgeCount ML MR
      (.inr ⟨.inl root, edge⟩)
  have hi : j.val = g.edges.length + root.val * edgeCount + edge.val :=
    g.macroEdgeEquiv_val_left same opposite edgeCount ML MR root edge
  change ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
    g.rightMacroEdges same opposite edgeCount MR).get j = _
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left (by
    simp only [List.length_append, g.leftMacroEdges_length]
    have h := blockOffset_lt root.isLt edge.isLt
    omega)]
  rw [List.getElem_append_right (by omega)]
  have hindex : j.val - g.edges.length =
      (finProdFinEquiv (root, edge)).val := by
    rw [hi]
    simp only [finProdFinEquiv_apply_val]
    rw [Nat.mul_comm edgeCount root.val]
    omega
  simp only [hindex]
  simpa only [List.get_eq_getElem, Fin.val_cast] using
    g.leftMacroEdges_get same opposite edgeCount ML root edge

/-- Right macro edges are read from the right macros. -/
theorem GraphCode.attachMacroFamilies_get_right (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (root : Fin g.rightVertices) (edge : Fin edgeCount) :
    (g.attachMacroFamilies same opposite edgeCount ML MR).edges.get
      (g.macroEdgeEquiv same opposite edgeCount ML MR
        (.inr ⟨.inr root, edge⟩)) =
      g.rightMacroEdge same opposite edgeCount root (MR root) edge := by
  let j : Fin ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
      g.rightMacroEdges same opposite edgeCount MR).length :=
    g.macroEdgeEquiv same opposite edgeCount ML MR
      (.inr ⟨.inr root, edge⟩)
  have hi : j.val = g.edges.length + g.leftVertices * edgeCount +
      root.val * edgeCount + edge.val :=
    g.macroEdgeEquiv_val_right same opposite edgeCount ML MR root edge
  change ((g.edges ++ g.leftMacroEdges same opposite edgeCount ML) ++
    g.rightMacroEdges same opposite edgeCount MR).get j = _
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right (by
    simp only [List.length_append, g.leftMacroEdges_length]
    omega)]
  have hindex : j.val -
      (g.edges ++ g.leftMacroEdges same opposite edgeCount ML).length =
      (finProdFinEquiv (root, edge)).val := by
    simp only [List.length_append, g.leftMacroEdges_length]
    rw [hi]
    simp only [finProdFinEquiv_apply_val]
    rw [Nat.mul_comm edgeCount root.val]
    omega
  simp only [hindex]
  simpa only [List.get_eq_getElem, Fin.val_cast] using
    g.rightMacroEdges_get same opposite edgeCount MR root edge

/-- Simultaneously attach one actual rooted graph at every old vertex. -/
def GraphCode.macroFamilyGraph (g : GraphCode) (hg : g.Valid)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :=
  PlanarHom.MultiGraph.attachFamily
    (W := fun _ : Fin g.leftVertices ⊕ Fin g.rightVertices =>
      Fin same ⊕ Fin opposite)
    (F := fun _ : Fin g.leftVertices ⊕ Fin g.rightVertices => Fin edgeCount)
    (toPlanarHomGraph (g.toGraph hg)) id
    (fun root => match root with
      | .inl i => (ML i).toLeftRootedGraph
      | .inr j => (MR j).toRightRootedGraph)

/-- The exact numbered code is incidence-equivalent to the simultaneous
rooted-family construction. Edge occurrences remain distinct. -/
def GraphCode.macroIncidenceEquiv (g : GraphCode) (hg : g.Valid)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (g.macroFamilyGraph hg same opposite edgeCount ML MR)
      (toPlanarHomGraph
        ((g.attachMacroFamilies same opposite edgeCount ML MR).toGraph
          (g.attachMacroFamilies_valid hg same opposite edgeCount ML MR))) where
  vertex := g.macroVertexEquiv same opposite
  edge := g.macroEdgeEquiv same opposite edgeCount ML MR
  src_eq := by
    rintro (edge | ⟨(root | root), edge⟩)
    · simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachMacroFamilies_get_old]
      simp only [Sum.elim_inl]
      exact (g.macroVertexEquiv_oldLeft same opposite
        ⟨(g.edges.get edge).1, (hg edge).1⟩).symm
    · cases h : (ML root).sameEnd edge with
      | none =>
        simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toLeftRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachMacroFamilies_get_left]
        simp [GraphCode.leftMacroEdge, h]
        exact (g.macroVertexEquiv_oldLeft same opposite root).symm
      | some site =>
        simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toLeftRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachMacroFamilies_get_left]
        simp [GraphCode.leftMacroEdge, h]
        exact (g.macroVertexEquiv_leftSame same opposite root site).symm
    · simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        PlanarHom.MultiGraph.attachFamilyVertex,
        RootedBipartiteMacro.toRightRootedGraph,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachMacroFamilies_get_right]
      simp [GraphCode.rightMacroEdge]
      exact (g.macroVertexEquiv_rightOpposite same opposite root
        ((MR root).oppositeEnd edge)).symm
  dst_eq := by
    rintro (edge | ⟨(root | root), edge⟩)
    · simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachMacroFamilies_get_old]
      exact (g.macroVertexEquiv_oldRight same opposite
        ⟨(g.edges.get edge).2, (hg edge).2⟩).symm
    · simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
        PlanarHom.MultiGraph.attachFamilyVertex,
        RootedBipartiteMacro.toLeftRootedGraph,
        toPlanarHomGraph, GraphCode.toGraph]
      simp only [g.attachMacroFamilies_get_left]
      simp [GraphCode.leftMacroEdge]
      exact (g.macroVertexEquiv_leftOpposite same opposite root
        ((ML root).oppositeEnd edge)).symm
    · cases h : (MR root).sameEnd edge with
      | none =>
        simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toRightRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachMacroFamilies_get_right]
        simp [GraphCode.rightMacroEdge, h]
        exact (g.macroVertexEquiv_oldRight same opposite root).symm
      | some site =>
        simp only [macroFamilyGraph, PlanarHom.MultiGraph.attachFamily,
          PlanarHom.MultiGraph.attachFamilyVertex,
          RootedBipartiteMacro.toRightRootedGraph,
          toPlanarHomGraph, GraphCode.toGraph]
        simp only [g.attachMacroFamilies_get_right]
        simp [GraphCode.rightMacroEdge, h]
        exact (g.macroVertexEquiv_rightSame same opposite root site).symm

/-- Any planar rooted macro family preserves the official plane promise.
The hypotheses concern actual rooted graphs at the old vertices. -/
theorem GraphCode.attachMacroFamilies_plane (g : GraphCode) (hg : g.Valid)
    (hplane : (g.toGraph hg).IsPlane)
    (same opposite edgeCount : ℕ)
    (ML : Fin g.leftVertices → RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin g.rightVertices → RootedBipartiteMacro same opposite edgeCount)
    (hML : ∀ root, (ML root).toLeftRootedGraph.Planar)
    (hMR : ∀ root, (MR root).toRightRootedGraph.Planar) :
    ∃ hv : (g.attachMacroFamilies same opposite edgeCount ML MR).Valid,
      ((g.attachMacroFamilies same opposite edgeCount ML MR).toGraph hv).IsPlane := by
  let hv := g.attachMacroFamilies_valid hg same opposite edgeCount ML MR
  have hG : (toPlanarHomGraph (g.toGraph hg)).Planar :=
    toPlanarHomGraph_planar hplane
  let H : (_ : Fin g.leftVertices ⊕ Fin g.rightVertices) →
      PlanarHom.RootedGraph (Fin same ⊕ Fin opposite) (Fin edgeCount) :=
    fun root => match root with
      | .inl i => (ML i).toLeftRootedGraph
      | .inr j => (MR j).toRightRootedGraph
  have hH : ∀ root, (H root).Planar := by
    intro root
    cases root with
    | inl i => exact hML i
    | inr j => exact hMR j
  have hFamily : (g.macroFamilyGraph hg same opposite edgeCount ML MR).Planar := by
    unfold GraphCode.macroFamilyGraph
    exact hG.attachFamily id H hH
  have hTarget :
      (toPlanarHomGraph
        ((g.attachMacroFamilies same opposite edgeCount ML MR).toGraph hv)).Planar :=
    (g.macroIncidenceEquiv hg same opposite edgeCount ML MR).planar_iff.mp hFamily
  exact ⟨hv, fromPlanarHomGraph_isPlane hTarget⟩

/-- The checked public plane query for a planar family of rooted macros. -/
noncomputable def PlaneInput.attachMacroFamilies
    (input : PlaneInput) (same opposite edgeCount : ℕ)
    (ML : Fin input.val.leftVertices →
      RootedBipartiteMacro same opposite edgeCount)
    (MR : Fin input.val.rightVertices →
      RootedBipartiteMacro same opposite edgeCount)
    (hML : ∀ root, (ML root).toLeftRootedGraph.Planar)
    (hMR : ∀ root, (MR root).toRightRootedGraph.Planar) : PlaneInput := by
  let hg := Classical.choose input.property
  let hplane := Classical.choose_spec input.property
  exact ⟨input.val.attachMacroFamilies same opposite edgeCount ML MR,
    input.val.attachMacroFamilies_plane hg hplane
      same opposite edgeCount ML MR hML hMR⟩

/-- Reindex a left-shore colouring into its original values and two
families of private values. The factors are, in order: old left vertices,
same-shore sites at left roots, and opposite-shore sites at right roots. -/
def GraphCode.macroLeftAssignmentEquiv (g : GraphCode)
    (same opposite : ℕ) (Colours : Type) :
    (Fin (g.macroLeftVertices same opposite) → Colours) ≃
      (Fin g.leftVertices → Colours) ×
      ((Fin g.leftVertices × Fin same → Colours) ×
        (Fin g.rightVertices × Fin opposite → Colours)) :=
  (Equiv.arrowCongr
      (macroLeftBlocks g.leftVertices g.rightVertices same opposite).symm
      (Equiv.refl Colours)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Colours).trans
      ((Equiv.prodCongr
          (Equiv.sumArrowEquivProdArrow _ _ Colours)
          (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)))

/-- Reindex a right-shore colouring into old right vertices, private
opposite sites at left roots, and private same sites at right roots. -/
def GraphCode.macroRightAssignmentEquiv (g : GraphCode)
    (same opposite : ℕ) (Colours : Type) :
    (Fin (g.macroRightVertices same opposite) → Colours) ≃
      (Fin g.rightVertices → Colours) ×
      ((Fin g.leftVertices × Fin opposite → Colours) ×
        (Fin g.rightVertices × Fin same → Colours)) :=
  (Equiv.arrowCongr
      (macroRightBlocks g.leftVertices g.rightVertices same opposite).symm
      (Equiv.refl Colours)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Colours).trans
      ((Equiv.prodCongr
          (Equiv.sumArrowEquivProdArrow _ _ Colours)
          (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)))

end SymPlGH.TwoSorted
