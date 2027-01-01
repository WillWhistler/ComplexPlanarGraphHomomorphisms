module

public import SymPlGH.Paper.Section14RecordReadoutDepthsBase
public import SymPlGH.Paper.Section14RecordNormReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveM2InvOp
public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts

/-!
# The depths of the readout leaves after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The rotation of the white face around `z` and the closing of the cups keep the trees and append nodes to the
program. The contraction keeps the trees but those of the two neighbours, which are re-rooted (with readout leaves
of the old trees), merged under the crossing by the string of the pieces, and brought to normal form
(`RTree.norm_readoutDepths`). So the readout leaves keep depths at most the length of the program
(`m2Op_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The tree of a record re-rooted at a dart** has readout leaves of depths at most the length of the program. -/
theorem Record.rerootAt_readoutDepths (hD : r.ReadoutDepths) (B j : ℕ) :
    ∀ y ∈ (r.rerootAt B j).readoutLeaves, y.2.2.2 ≤ r.program.length := by
  have ht : ∀ y ∈ (r.treeAt j).2.readoutLeaves, y.2.2.2 ≤ r.program.length := by
    intro y hy
    rcases treeAt_tree (r := r) j with h | h
    · exact hD _ h y hy
    · rw [h] at hy
      simp [RTree.readoutLeaves, RForest.readoutLeaves] at hy
  intro y hy
  unfold Record.rerootAt at hy
  split at hy
  · exact ht y hy
  · rcases RTree.readoutLeaves_rerootIn_sub _ _ _ _ y hy with h | h
    · exact ht y h
    · simp [RTree.readoutLeaves] at h

/-- **The merged tree of the contraction before its normal form** has readout leaves of depths at most the length of
the program written for the pieces. -/
theorem Record.m2Mg_readoutDepths (hD : r.ReadoutDepths) :
    ∀ y ∈ (r.m2Mg d).readoutLeaves, y.2.2.2 ≤ (r.m2Wy d).1.length := by
  obtain ⟨more, hm⟩ := m2Write_grow r.program (intervalPieces (r.m2Fz d))
  have hlen : r.program.length ≤ (r.m2Wy d).1.length := by
    unfold Record.m2Wy; rw [hm, List.length_append]; omega
  have h₁ := Record.rerootAt_readoutDepths hD r.keyBound (r.m2Ra d)
  have h₂ := Record.rerootAt_readoutDepths hD r.keyBound (r.graph.R (r.graph.L (r.m2z d)))
  intro y hy
  unfold Record.m2Mg m2Merge at hy
  split at hy
  · simp only [RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · have := h₁ y hy; omega
    · have := h₂ y hy; omega
  · simp only [m2Raw, RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · have := h₁ y hy; omega
    · have := h₂ y hy; omega

/-- **The contraction with its cups keeps the readout depths below the program.** -/
theorem m2Core_readoutDepths (hD : r.ReadoutDepths) (h : m2Core r d = some r') : r'.ReadoutDepths := by
  have hle := (m2Core_extends h).programLength_le
  intro t ht y hy
  rcases m2Core_trees_cases h t ht with rfl | ht | rfl
  · rw [m2Core_program_eq h]
    exact RTree.norm_readoutDepths (r.m2Mg d) ((r.m2Wy d).1, 2 * r.keyBound + 1)
      (Record.m2Mg_readoutDepths hD) y hy
  · have := hD t ht y hy
    omega
  · simp [RTree.readoutLeaves, RForest.readoutLeaves] at hy

private theorem pushAll_grow_m2 (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m, hm⟩ := pushAll_grow_m2 ws xs
    simp only [pushAll]
    generalize (pushAll ws xs).1 = acc at hm ⊢
    rw [hm]
    cases acc <;> cases x.2 <;> simp [pushNodeS]

/-- **The rotation of the white face around `z`** keeps the shape and appends nodes. -/
theorem m2RotStage_shapeKept {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) : r.ShapeKept (m2RotStage ops r d) := by
  unfold m2RotStage
  split
  · refine Record.ShapeKept.trans ?_ (Record.shapeKept_rotFace _ ops _ _ _)
    obtain ⟨more, hm⟩ := pushAll_grow_m2 r.program ((r.m2RotItems d).reverse.map fun x => (x.1, !x.2))
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨more, hm⟩, ⟨[], by simp⟩⟩
  · exact Record.ShapeKept.refl r

/-- **The closing of the cups** keeps the trees and appends nodes. -/
theorem m2CloseStage_readoutDepths (dead : Bool) (top pos y : ℕ) (hD : r.ReadoutDepths) :
    (m2CloseStage dead top pos y r).ReadoutDepths := by
  obtain ⟨more, hm⟩ := m2CloseStage_program dead top pos y r
  refine hD.of_trees (fun t ht => ?_) (by rw [hm, List.length_append]; omega)
  cases dead
  · exact ht
  · exact ht

/-- **The contraction keeps the readout depths below the program** (Lemma 14.8 on records). -/
theorem m2Op_readoutDepths {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (hD : r.ReadoutDepths) (h : m2Op ops r d = some r') :
    r'.ReadoutDepths := by
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops h
  exact m2CloseStage_readoutDepths _ _ _ _
    (m2Core_readoutDepths (hD.of_shapeKept (m2RotStage_shapeKept ops r d)) h₂)

end SymPlGH.Paper.Section14Record
