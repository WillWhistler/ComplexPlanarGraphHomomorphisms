module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedTrees
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The numbers of the trees after the shaded doubled leaf (proof of Lemma 14.23)

The shaded doubled leaf grafts as the shaded bigon does, a closed end taking its tree and its graft together
(`closedWith`). The grafted trees have their numbers at most `3 Y + 2 T + S + 3` and at most `(T + 2) (6 T + 3)`
nodes, and their normal forms, the closed tree of the leaf and the tree of the hub, have their numbers at most
`6 Y + 6 S + 120 (T + 2) (6 T + 3) + 30` (`sl_leafTree_payload`, `sl_hubTree_payload`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record} {Y : ℕ} (hI : RunInv K r) (hY : r.Old Y) (d : ℕ)
include hI hY

theorem sb_xg_payload : (r.sbParts d).xg.Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  obtain ⟨⟨m₁, e₁⟩, -, hP⟩ := Record.sb_sI_spec hI d
  obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
  have hl : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sLL.2.length := by rw [e₃]; simp
  rw [show (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
    from rfl]
  refine xgR_payload (by unfold sbP₁; omega) (fun q hq => ?_) fun f hf => (sb_JI_payload hY d f hf).mono (by
    unfold sbP₁; omega)
  have := hP q hq; unfold sbP₁; omega

theorem sb_yg_payload : (r.sbParts d).yg.Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  obtain ⟨⟨m₂, e₂⟩, -, hP⟩ := Record.sb_sL_spec hI d
  obtain ⟨-, -, -, ⟨m₃, e₃⟩⟩ := Record.sb_sLL_spec hI d
  have hl : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sLL.2.length := by rw [e₃]; simp
  have hL := sb_sL_length (r := r) d
  rw [show (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 from rfl]
  refine ygR_payload _ _ _ (fun k hk => ?_) (fun o ho q hq => ?_)
    fun f hf => (sb_JI_payload hY d f hf).mono (by unfold sbP₁; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    have := List.mem_range.1 hi
    unfold sbP₁; omega
  · cases hq
    have := hP q ho; unfold sbP₁; omega

omit hI in
theorem sb_vx_payload : (r.sbParts d).vx.1.2.Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  have hv := sbRerootAt_payload r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
    (vertex_payload_getD hY _) (by
      have := hY.name_le (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1
      unfold DartCode.sbCname; omega)
  exact hv.mono (by unfold sbP₁; omega)

omit hI in
theorem sb_vy_payload : (r.sbParts d).vy.1.2.Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  have hv := sbRerootAt_payload r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
    (vertex_payload_getD hY _) (by
      have := hY.name_le (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1
      unfold DartCode.sbCname; omega)
  exact hv.mono (by unfold sbP₁; omega)

omit hI hY in
theorem sb_vx_nodes : (r.sbParts d).vx.1.2.nodes ≤ r.treeNodes + 2 := by
  have h₂ := sbRerootAt_nodes_le r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
  have h₃ := vertex_nodes_getD (r := r) (r.sbParts d).ix
  show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).1.2.nodes ≤ _
  omega

omit hI hY in
theorem sb_vy_nodes : (r.sbParts d).vy.1.2.nodes ≤ r.treeNodes + 2 := by
  have h₂ := sbRerootAt_nodes_le r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
  have h₃ := vertex_nodes_getD (r := r) (r.sbParts d).iy
  show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).1.2.nodes ≤ _
  omega

omit hI hY in
theorem sb_xg_nodes : (r.sbParts d).xg.nodes ≤ 2 * r.treeNodes + 2 := by
  have h₄ := xgR_nodes_le (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have h₅ := sb_JI_nodes (r := r) d
  show (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).nodes ≤ _
  omega

omit hI hY in
theorem sb_yg_nodes : (r.sbParts d).yg.nodes ≤ 6 * r.treeNodes + 1 := by
  have h₄ := ygR_nodes_le ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  have h₅ := sb_JI_nodes (r := r) d
  show (ygR ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1).nodes ≤ _
  omega

/-- The tree of `x` of the shaded doubled leaf before its normal form. -/
abbrev slTxPre (r : Record) (d : ℕ) : RTree :=
  if r.graph.slClosedX d then closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg else r.sbTx d

/-- The tree of `y` of the shaded doubled leaf before its normal form. -/
abbrev slTyPre (r : Record) (d : ℕ) : RTree :=
  if r.graph.slClosedY d then closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg else r.sbTy d

theorem slTx_payload : (slTxPre r d).Payload (sbP₁ r d Y) := by
  unfold slTxPre
  split
  · exact ⟨sb_vx_payload hY d, sb_xg_payload hI hY d, trivial⟩
  · exact sbTx_payload hI hY d

theorem slTy_payload : (slTyPre r d).Payload (sbP₁ r d Y) := by
  unfold slTyPre
  split
  · exact ⟨sb_vy_payload hY d, sb_yg_payload hI hY d, trivial⟩
  · exact sbTy_payload hI hY d

omit hI hY in
theorem slTx_nodes : (slTxPre r d).nodes ≤ sbN r := by
  unfold slTxPre
  split
  · have := sb_vx_nodes (r := r) d
    have := sb_xg_nodes (r := r) d
    simp only [closedWith, RTree.nodes, RForest.nodes]
    unfold sbN; nlinarith
  · exact sbTx_nodes (r := r) d

omit hI hY in
theorem slTy_nodes : (slTyPre r d).nodes ≤ sbN r := by
  unfold slTyPre
  split
  · have := sb_vy_nodes (r := r) d
    have := sb_yg_nodes (r := r) d
    simp only [closedWith, RTree.nodes, RForest.nodes]
    unfold sbN; nlinarith
  · exact sbTy_nodes (r := r) d

/-- **The normal forms of the shaded doubled leaf have their numbers bounded.** -/
theorem sl_norm_payload :
    (r.slParts d).nx.1.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) ∧
      (r.slParts d).ny.1.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) := by
  have hb := sbKeyBound_le hY
  have hL := sb_sL_length (r := r) d
  have hTN : r.treeNodes ≤ sbN r := by unfold sbN; nlinarith
  have cx := (slTxPre r d).code_length_le
  have nx := slTx_nodes (r := r) d
  have Ax := allLe_code_of_payload (slTx_payload hI hY d)
  obtain ⟨Vx, Sx⟩ := norm_bounds (slTxPre r d) (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (sbP₁ r d Y + 5 * (slTxPre r d).nodes + 3) (by omega) Ax
  have cy := (slTyPre r d).code_length_le
  have ny := slTy_nodes (r := r) d
  have Ay := allLe_code_of_payload (slTy_payload hI hY d)
  obtain ⟨Vy, -⟩ := norm_bounds (slTyPre r d) (r.slParts d).nx.2.1.1 (r.slParts d).nx.2.1.2
    (sbP₁ r d Y + 5 * (slTyPre r d).nodes + 3) (by omega) Ay
  obtain ⟨more, hm, hml, -, hk⟩ := Sx
  have ex : (r.slParts d).nx = (slTxPre r d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) := rfl
  have ey : (r.slParts d).ny = (slTyPre r d).norm (r.slParts d).nx.2.1 := rfl
  rw [← ex] at Vx hm hk
  rw [← ey] at Vy
  have hlen : (r.slParts d).nx.2.1.1.length ≤ (r.sbParts d).sLL.2.length + 9 * (slTxPre r d).code.length := by
    rw [hm, List.length_append]; omega
  exact ⟨Vx.1.mono (by unfold normP sbP₁; omega), Vy.1.mono (by unfold normP sbP₁; omega)⟩

theorem sl_leafTree_payload :
    (r.slLeafTree d).Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) := by
  obtain ⟨h₁, h₂⟩ := sl_norm_payload hI hY d
  unfold Record.slLeafTree
  split
  · exact h₂
  · exact h₁

theorem sl_hubTree_payload :
    (r.slHubTree d).Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) := by
  obtain ⟨h₁, h₂⟩ := sl_norm_payload hI hY d
  unfold Record.slHubTree
  split
  · exact h₁
  · exact h₂

/-- **The program after the normal forms of the shaded doubled leaf extends the program of the record.** -/
theorem sl_program_ext_norm : ∃ m, r.slProgram d = r.program ++ m := by
  have hb := sbKeyBound_le hY
  obtain ⟨m₀, e₀⟩ := (Record.sb_sLL_spec hI d).1
  have Ax := allLe_code_of_payload (slTx_payload hI hY d)
  obtain ⟨mx, hmx, -⟩ := (norm_bounds (slTxPre r d) (r.sbParts d).sLL.2
    (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (sbP₁ r d Y + 5 * (slTxPre r d).nodes + 3) (by omega) Ax).2
  have Ay := allLe_code_of_payload (slTy_payload hI hY d)
  obtain ⟨my, hmy, -⟩ := (norm_bounds (slTyPre r d) (r.slParts d).nx.2.1.1 (r.slParts d).nx.2.1.2
    (sbP₁ r d Y + 5 * (slTyPre r d).nodes + 3) (by omega) Ay).2
  have ex : (r.slParts d).nx = (slTxPre r d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) := rfl
  have ey : (r.slParts d).ny = (slTyPre r d).norm (r.slParts d).nx.2.1 := rfl
  rw [← ex] at hmx
  rw [← ey] at hmy
  refine ⟨m₀ ++ mx ++ my, ?_⟩
  unfold Record.slProgram
  rw [hmy, hmx, e₀]
  simp

end SymPlGH.Paper.Section14Record
