module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvTrees
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordNormReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveShadedReadoutDepths

/-!
# The depths of the readout leaves after the shaded doubled leaf (proof of Lemma 14.23)

The normal forms of the trees of the two ends of the bigon keep the depths of their readout leaves at most the length
of the program they write (`Record.slHubTree_depths`, `Record.slLeafTree_depths`); the other trees after the move are
trees of the record before it, on a longer program; so the record after the move keeps the depths of its readout
leaves (`shadedLeafOp_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

mutual
theorem RTree.readoutLeaves_sbSubstCorner (k : ℕ) (s : RTree) : ∀ (t : RTree) (y : ℕ × ℕ × ℕ × ℕ),
    y ∈ (RTree.sbSubstCorner k s t).readoutLeaves → y ∈ t.readoutLeaves ∨ y ∈ s.readoutLeaves
  | .equality cs, y, h => RForest.readoutLeaves_sbSubstCorner k s cs y h
  | .crossing _ _ _ t, y, h => RTree.readoutLeaves_sbSubstCorner k s t y h
  | .readout _ _ _ _, y, h => .inl h
  | .corner c, y, h => by
    simp only [RTree.sbSubstCorner] at h
    split at h
    · exact .inr h
    · exact .inl h

theorem RForest.readoutLeaves_sbSubstCorner (k : ℕ) (s : RTree) : ∀ (cs : RForest) (y : ℕ × ℕ × ℕ × ℕ),
    y ∈ (RForest.sbSubstCorner k s cs).readoutLeaves → y ∈ cs.readoutLeaves ∨ y ∈ s.readoutLeaves
  | .nil, y, h => .inl h
  | .cons t rest, y, h => by
    simp only [RForest.sbSubstCorner, RForest.readoutLeaves, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases RTree.readoutLeaves_sbSubstCorner k s t y h with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · rcases RForest.readoutLeaves_sbSubstCorner k s rest y h with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'
end

theorem RTree.readoutLeaves_closedWith (t g : RTree) :
    (closedWith t g).readoutLeaves = t.readoutLeaves ++ g.readoutLeaves := by
  simp [closedWith, RTree.readoutLeaves, RForest.readoutLeaves]

section Depths

variable {r : Record} (hI : RunInv K r) (hD : r.ReadoutDepths) (d : ℕ)
include hI hD

/-- The tree of the end `x` before its normal form has its readout depths below the program of the bigon. -/
theorem Record.sl_pre_x_depths :
    ∀ y ∈ (r.slTx d).readoutLeaves, y.2.2.2 ≤ (r.sbParts d).sLL.2.length := by
  obtain ⟨hvx, -, hxg, -⟩ := Record.sbParts_readoutDepths hI hD d
  intro y hy
  unfold Record.slTx at hy
  split at hy
  · rw [RTree.readoutLeaves_closedWith] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hvx y h
    · exact hxg y h
  · rcases RTree.readoutLeaves_sbSubstCorner _ _ _ y hy with h | h
    · exact hvx y h
    · exact hxg y h

/-- The tree of the end `y` before its normal form has its readout depths below the program after the normal form at
`x`. -/
theorem Record.sl_pre_y_depths :
    ∀ y ∈ (r.slTy d).readoutLeaves, y.2.2.2 ≤ (r.slParts d).nx.2.1.1.length := by
  obtain ⟨-, hvy, -, hyg⟩ := Record.sbParts_readoutDepths hI hD d
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  have hle : (r.sbParts d).sLL.2.length ≤ (r.slParts d).nx.2.1.1.length := by
    rw [ea, List.length_append]; dsimp only; omega
  intro y hy
  unfold Record.slTy at hy
  split at hy
  · rw [RTree.readoutLeaves_closedWith] at hy
    rcases List.mem_append.mp hy with h | h
    · exact (hvy y h).trans hle
    · exact (hyg y h).trans hle
  · rcases RTree.readoutLeaves_sbSubstCorner _ _ _ y hy with h | h
    · exact (hvy y h).trans hle
    · exact (hyg y h).trans hle

/-- The normal form at `x` keeps the depths of its readout leaves below its program. -/
theorem Record.slNx_depths :
    ∀ y ∈ (r.slParts d).nx.1.readoutLeaves, y.2.2.2 ≤ (r.slParts d).nx.2.1.1.length := by
  rw [Record.slParts_nx]
  exact RTree.norm_readoutDepths (r.slTx d) _ (Record.sl_pre_x_depths hI hD d)

/-- The normal form at `y` keeps the depths of its readout leaves below its program. -/
theorem Record.slNy_depths :
    ∀ y ∈ (r.slParts d).ny.1.readoutLeaves, y.2.2.2 ≤ (r.slProgram d).length := by
  rw [show r.slProgram d = (r.slParts d).ny.2.1.1 from rfl, Record.slParts_ny]
  exact RTree.norm_readoutDepths (r.slTy d) _ (Record.sl_pre_y_depths hI hD d)

/-- **The tree of the hub after the move has its readout depths below the program of the normal forms.** -/
theorem Record.slHubTree_depths :
    ∀ y ∈ (r.slHubTree d).readoutLeaves, y.2.2.2 ≤ (r.slProgram d).length := by
  unfold Record.slHubTree
  split
  · intro y hy
    obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    have := Record.slNx_depths hI hD d y hy
    rw [show r.slProgram d = (r.slParts d).ny.2.1.1 from rfl, hm, List.length_append]
    omega
  · exact Record.slNy_depths hI hD d

/-- **The closed tree of the leaf in normal form has its readout depths below the program of the normal forms.** -/
theorem Record.slLeafTree_depths :
    ∀ y ∈ (r.slLeafTree d).readoutLeaves, y.2.2.2 ≤ (r.slProgram d).length := by
  unfold Record.slLeafTree
  split
  · exact Record.slNy_depths hI hD d
  · intro y hy
    obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    have := Record.slNx_depths hI hD d y hy
    rw [show r.slProgram d = (r.slParts d).ny.2.1.1 from rfl, hm, List.length_append]
    omega

end Depths

/-- **The record after the shaded doubled leaf keeps the depths of its readout leaves.** -/
theorem shadedLeafOp_readoutDepths (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} (hI : RunInv K r)
    (hD : r.ReadoutDepths) (h : shadedLeafOpAt ops test scale r d = some r') : r'.ReadoutDepths := by
  obtain ⟨-, -, -, ⟨more, hm⟩, -⟩ := shadedLeafOp_some ops test scale h
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  intro t ht y hy
  rw [hm, List.length_append]
  rcases shadedLeafOp_trees_cases ops test scale h t ht with rfl | ht
  · have := Record.slHubTree_depths hI hD d y hy
    omega
  · have := hD t ht y hy
    rw [hm₀, List.length_append]
    omega

end SymPlGH.Paper.Section14Record
