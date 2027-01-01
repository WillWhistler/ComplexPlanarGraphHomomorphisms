module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape
public import SymPlGH.Paper.Section14RecordMoveShadedBounds
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends

/-!
# The tallies of the trees after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon the record after the shaded doubled leaf drops the tree of the leaf and the hanging trees
of the bigon and replaces the tree of the hub by its new tree (`sl_sum`). The new tree of the hub has the corner
leaves of the old one but the graft corner, and the readout leaves of the old one and of the hanging trees on its side
(`sl_hub_tally`); the tree of the leaf has no corner leaf. So the move removes one corner leaf, one vertex tree, and
no readout leaf is added (`sl_treeCorners`, `sl_treeReadouts`, `sl_vertexTrees_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem sum_eraseIdx_add {α : Type} (f : α → ℕ) : ∀ (l : List α) (j : ℕ) (dflt : α), j < l.length →
    ((l.eraseIdx j).map f).sum + f (l.getD j dflt) = (l.map f).sum
  | [], _, _, h => by simp at h
  | x :: l, 0, _, _ => by simp; omega
  | x :: l, j + 1, dflt, h => by
    have := sum_eraseIdx_add f l j dflt (by simpa using h)
    simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]
    omega

theorem map_eraseIdx_sl {α β : Type} (f : α → β) : ∀ (l : List α) (j : ℕ), (l.eraseIdx j).map f = (l.map f).eraseIdx j
  | [], _ => rfl
  | x :: l, 0 => rfl
  | x :: l, j + 1 => by simp [List.eraseIdx_cons_succ, map_eraseIdx_sl f l j]

variable {r : Record} {d : ℕ}

/-- The index of the hub among the vertex trees. -/
def Record.slIh (r : Record) (d : ℕ) : ℕ := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy

/-- The index of the leaf among the vertex trees. -/
def Record.slIl (r : Record) (d : ℕ) : ℕ := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix

/-- **A tally over the trees after the shaded doubled leaf**: that of the trees before, the trees of the hub and the
leaf and the hanging trees of the bigon taken out and the new tree of the hub put in. -/
theorem sl_sum (h : SLShape r d) {r' : Record}
    (hvt : r'.vertexTrees = ((r.vertexTrees.set (r.slIh d)
        ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1, r.slHubTree d)).eraseIdx
          (r.slIl d)).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)) (f : RTree → ℕ) :
    (r'.trees.map f).sum + f (r.vertexTrees.getD (r.slIh d) (0, .equality .nil)).2 +
        f (r.vertexTrees.getD (r.slIl d) (0, .equality .nil)).2 +
        (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum =
      (r.trees.map f).sum + f (r.slHubTree d) := by
  have hne : r.slIh d ≠ r.slIl d := by
    unfold Record.slIh Record.slIl; split
    · exact h.ix_ne
    · exact Ne.symm h.ix_ne
  have hih : r.slIh d < r.vertexTrees.length := by unfold Record.slIh; split <;> [exact h.ix_lt; exact h.iy_lt]
  have hil : r.slIl d < r.vertexTrees.length := by unfold Record.slIl; split <;> [exact h.iy_lt; exact h.ix_lt]
  have hv : r'.vertexTrees.map Prod.snd =
      (((r.vertexTrees.map Prod.snd).set (r.slIh d) (r.slHubTree d)).eraseIdx (r.slIl d)) := by
    rw [hvt, List.map_map, map_eraseIdx_sl, List.map_set]
    rfl
  have hs : ((r'.stretches.flatMap fun s => s.2.map Prod.snd).map f).sum =
      (((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).map f).sum := by
    rw [hst, List.flatMap_map]
  have h₁ := sum_eraseIdx_add f ((r.vertexTrees.map Prod.snd).set (r.slIh d) (r.slHubTree d)) (r.slIl d)
    (.equality .nil) (by simpa using hil)
  have h₂ := sum_map_set_add f (r.vertexTrees.map Prod.snd) (r.slIh d) (r.slHubTree d) (.equality .nil)
    (by simpa using hih)
  rw [list_getD_set_ne _ _ _ hne, getD_map_snd] at h₁
  rw [getD_map_snd] at h₂
  have hsp := Record.stretch_split r d f
  have hrem : (((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).map fun g => f g.2).sum =
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum := (h.removed.map fun g => f g.2).sum_eq
  rw [Record.trees_sum_split, Record.trees_sum_split, hv, hs]
  omega

/-- **The new tree of the hub**: the corner leaves of the old tree of the hub but the graft corner, and the readout
leaves of the old tree and of the hanging trees on its side. -/
theorem sl_hub_tally (h : SLShape r d) (hf : r.graph.slFinal d = false)
    (hc : if r.graph.slSide d then
        (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1
      else (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) :
    (r.slHubTree d).corners + 1 = (r.vertexTrees.getD (r.slIh d) (0, .equality .nil)).2.corners ∧
      (r.slHubTree d).readoutKeys.length = (r.vertexTrees.getD (r.slIh d) (0, .equality .nil)).2.readoutKeys.length +
        stretchSideSum (fun t => t.readoutKeys.length) (!r.graph.slSide d) ((r.sbParts d).J ++ (r.sbParts d).I) := by
  unfold Record.slHubTree Record.slIh
  cases hs : r.graph.slSide d
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    have hcl : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hf]; rfl
    obtain ⟨v₁, v₂, v₃⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootY
    obtain ⟨-, -, g₃, g₄⟩ := ygR_tally ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
    have hy : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
    have hc0 : (r.sbParts d).yg.corners = 0 := by rw [hy, g₄]; exact stretchSideSum_corners_zero h.hangFree true
    have c₁ := RTree.corners_substCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg hc0 (r.sbParts d).vy.1.2
    have c₂ := RTree.readouts_sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
    rw [hc] at c₁ c₂
    rw [← hy] at g₃
    obtain ⟨-, -, -, -, -, n₆, n₇⟩ := RTree.norm_counts (r.slTy d) (r.slParts d).nx.2.1
    rw [← Record.slParts_ny, Record.slTy, if_neg (by rw [hcl]; decide)] at n₆ n₇
    have e₂ : (r.sbParts d).vy.1.2.readoutKeys.length = _ := v₂
    have e₃ : (r.sbParts d).vy.1.2.corners = _ := v₃
    refine ⟨by rw [n₆]; omega, by rw [n₇, c₂, g₃, one_mul, e₂]; rfl⟩
  · simp only [hs, ↓reduceIte] at hc ⊢
    have hcl : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hf]; rfl
    obtain ⟨v₁, v₂, v₃⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootX
    obtain ⟨-, -, g₃, g₄⟩ := xgR_tally (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
    have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    have hc0 : (r.sbParts d).xg.corners = 0 := by rw [hx, g₄]; exact stretchSideSum_corners_zero h.hangFree false
    have c₁ := RTree.corners_substCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg hc0 (r.sbParts d).vx.1.2
    have c₂ := RTree.readouts_sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
    rw [hc] at c₁ c₂
    rw [← hx] at g₃
    obtain ⟨-, -, -, -, -, n₆, n₇⟩ := RTree.norm_counts (r.slTx d)
      ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    rw [← Record.slParts_nx, Record.slTx, if_neg (by rw [hcl]; decide)] at n₆ n₇
    have e₂ : (r.sbParts d).vx.1.2.readoutKeys.length = _ := v₂
    have e₃ : (r.sbParts d).vx.1.2.corners = _ := v₃
    refine ⟨by rw [n₆]; omega, by rw [n₇, c₂, g₃, one_mul, e₂]; rfl⟩

/-- The tree of the leaf has no corner leaf. -/
theorem sl_leaf_corners (h : SLShape r d) : (r.vertexTrees.getD (r.slIl d) (0, .equality .nil)).2.corners = 0 := by
  unfold Record.slIl
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (h.closedX (by unfold DartCode.slClosedX; rw [hs]; rfl)).2
  · simp only [↓reduceIte]
    exact (h.closedY (by unfold DartCode.slClosedY; rw [hs]; rfl)).2

/-- **The shaded doubled leaf removes one corner leaf, adds no readout leaf and removes one vertex tree**, away from
the final digon. -/
theorem sl_tallies (h : SLShape r d) (hf : r.graph.slFinal d = false)
    (hc : if r.graph.slSide d then
        (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1
      else (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) {r' : Record}
    (hvt : r'.vertexTrees = ((r.vertexTrees.set (r.slIh d)
        ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1, r.slHubTree d)).eraseIdx
          (r.slIl d)).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)) :
    r'.treeCorners + 1 = r.treeCorners ∧ r'.treeReadouts ≤ r.treeReadouts ∧
      r'.vertexTrees.length + 1 = r.vertexTrees.length := by
  have sc := sl_sum h hvt hst RTree.corners
  have sr := sl_sum h hvt hst fun t => t.readoutKeys.length
  obtain ⟨t₁, t₂⟩ := sl_hub_tally h hf hc
  have hl := sl_leaf_corners h
  have h0 : (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.corners).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact h.hangFree g hg
  have hside := stretchSideSum_le_sum (fun t => t.readoutKeys.length) (!r.graph.slSide d)
    ((r.sbParts d).J ++ (r.sbParts d).I)
  have hil : r.slIl d < r.vertexTrees.length := by unfold Record.slIl; split <;> [exact h.iy_lt; exact h.ix_lt]
  have hR : r.treeReadouts = (r.trees.map fun t => t.readoutKeys.length).sum := rfl
  have hR' : r'.treeReadouts = (r'.trees.map fun t => t.readoutKeys.length).sum := rfl
  refine ⟨by unfold Record.treeCorners; omega, by omega, ?_⟩
  rw [hvt, List.length_map, List.length_eraseIdx_of_lt (by simpa using hil), List.length_set]
  omega

end SymPlGH.Paper.Section14Record
