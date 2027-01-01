module

public import SymPlGH.Paper.Section14RecordMoveShadedCounts

/-!
# The tallies of the trees of the shaded bigon (proof of Lemma 14.23)

The crossings, readout leaves and corner leaves of the trees that the shaded bigon writes: re-rooting at a corner
leaf keeps the crossings and the readout leaves (`RTree.crossings_rerootIn`, `RTree.readoutKeys_rerootIn`); a tree in
place of a corner leaf adds its tallies once for each occurrence of the leaf (`RTree.crossings_sbSubstCorner`,
`RTree.readouts_sbSubstCorner`); the graft at `P_x` has at most one crossing and the tallies of the trees of the left
side, the graft at `Q_y` at most one crossing for each tree of the left side and the tallies of the trees of the right
side (`xgR_tally`, `ygR_tally`); the items of a tree are two for each crossing and one for each readout leaf
(`RTree.ritems_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Re-rooting -/

mutual
theorem RTree.crossings_rerootIn (b k : ℕ) :
    ∀ (t H : RTree), k ∈ t.cornerNames →
      (t.rerootIn b k H).crossingKeys.length = t.crossingKeys.length + H.crossingKeys.length
  | .equality cs, H, hk => by
    simp only [RTree.rerootIn, RTree.crossingKeys]
    have := RForest.crossings_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, hk => by
    simp only [RTree.rerootIn, RTree.crossingKeys]
    have := RTree.crossings_rerootIn b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simp only [RTree.crossingKeys, List.length_cons] at this
    simp only [List.length_cons]
    omega
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner c, H, _ => by simp [RTree.rerootIn, RTree.crossingKeys]

theorem RForest.crossings_rerootIn (b k : ℕ) :
    ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
      (cs.rerootIn b k H pre).crossingKeys.length =
        cs.crossingKeys.length + H.crossingKeys.length + (pre.map fun t => t.crossingKeys.length).sum
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    by_cases ht : k ∈ t.cornerNames
    · rw [if_pos ht, RTree.crossings_rerootIn b k t _ ht]
      simp only [RTree.crossingKeys, RForest.crossingKeys_ofTrees, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, RForest.sum_trees_crossingKeys, List.map_reverse, List.sum_reverse, RForest.crossingKeys,
        List.length_append]
      omega
    · rw [if_neg ht]
      have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk; exact hk.resolve_left ht
      rw [RForest.crossings_rerootIn b k rest H (t :: pre) hr]
      simp only [List.map_cons, List.sum_cons, RForest.crossingKeys, List.length_append]
      omega
end

mutual
theorem RTree.readoutKeys_rerootIn (b k : ℕ) :
    ∀ (t H : RTree), k ∈ t.cornerNames →
      (t.rerootIn b k H).readoutKeys.length = t.readoutKeys.length + H.readoutKeys.length
  | .equality cs, H, hk => by
    simp only [RTree.rerootIn, RTree.readoutKeys]
    have := RForest.readoutKeys_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, hk => by
    simp only [RTree.rerootIn, RTree.readoutKeys]
    have := RTree.readoutKeys_rerootIn b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.readoutKeys] using this
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner c, H, _ => by simp [RTree.rerootIn, RTree.readoutKeys]

theorem RForest.readoutKeys_rerootIn (b k : ℕ) :
    ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
      (cs.rerootIn b k H pre).readoutKeys.length =
        cs.readoutKeys.length + H.readoutKeys.length + (pre.map fun t => t.readoutKeys.length).sum
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    by_cases ht : k ∈ t.cornerNames
    · rw [if_pos ht, RTree.readoutKeys_rerootIn b k t _ ht]
      simp only [RTree.readoutKeys, RForest.readoutKeys_ofTrees, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, RForest.sum_trees_readoutKeys, List.map_reverse, List.sum_reverse, RForest.readoutKeys,
        List.length_append]
      omega
    · rw [if_neg ht]
      have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk; exact hk.resolve_left ht
      rw [RForest.readoutKeys_rerootIn b k rest H (t :: pre) hr]
      simp only [List.map_cons, List.sum_cons, RForest.readoutKeys, List.length_append]
      omega
end

/-! ## A tree in place of a corner leaf -/

mutual
theorem RTree.crossings_sbSubstCorner (k : ℕ) (s : RTree) :
    ∀ t : RTree, (RTree.sbSubstCorner k s t).crossingKeys.length =
      t.crossingKeys.length + t.cornerNames.count k * s.crossingKeys.length
  | .equality cs => by
    simp only [RTree.sbSubstCorner, RTree.crossingKeys, RTree.cornerNames]
    exact RForest.crossings_sbSubstCorner k s cs
  | .crossing key p inv c => by
    simp only [RTree.sbSubstCorner, RTree.crossingKeys, RTree.cornerNames, List.length_cons]
    rw [RTree.crossings_sbSubstCorner k s c]
    omega
  | .readout _ _ _ _ => by simp [RTree.sbSubstCorner, RTree.crossingKeys, RTree.cornerNames]
  | .corner c => by
    by_cases h : c = k
    · subst h; simp [RTree.sbSubstCorner, RTree.crossingKeys, RTree.cornerNames]
    · simp [RTree.sbSubstCorner, RTree.crossingKeys, RTree.cornerNames, h, List.count_cons, Ne.symm h]

theorem RForest.crossings_sbSubstCorner (k : ℕ) (s : RTree) :
    ∀ cs : RForest, (cs.sbSubstCorner k s).crossingKeys.length =
      cs.crossingKeys.length + cs.cornerNames.count k * s.crossingKeys.length
  | .nil => by simp [RForest.sbSubstCorner, RForest.crossingKeys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.sbSubstCorner, RForest.crossingKeys, RForest.cornerNames, List.count_append,
      List.length_append]
    rw [RTree.crossings_sbSubstCorner k s t, RForest.crossings_sbSubstCorner k s rest]
    ring
end

mutual
theorem RTree.readouts_sbSubstCorner (k : ℕ) (s : RTree) :
    ∀ t : RTree, (RTree.sbSubstCorner k s t).readoutKeys.length =
      t.readoutKeys.length + t.cornerNames.count k * s.readoutKeys.length
  | .equality cs => by
    simp only [RTree.sbSubstCorner, RTree.readoutKeys, RTree.cornerNames]
    exact RForest.readouts_sbSubstCorner k s cs
  | .crossing key p inv c => by
    simp only [RTree.sbSubstCorner, RTree.readoutKeys, RTree.cornerNames]
    exact RTree.readouts_sbSubstCorner k s c
  | .readout _ _ _ _ => by simp [RTree.sbSubstCorner, RTree.readoutKeys, RTree.cornerNames]
  | .corner c => by
    by_cases h : c = k
    · subst h; simp [RTree.sbSubstCorner, RTree.readoutKeys, RTree.cornerNames]
    · simp [RTree.sbSubstCorner, RTree.readoutKeys, RTree.cornerNames, h, List.count_cons, Ne.symm h]

theorem RForest.readouts_sbSubstCorner (k : ℕ) (s : RTree) :
    ∀ cs : RForest, (cs.sbSubstCorner k s).readoutKeys.length =
      cs.readoutKeys.length + cs.cornerNames.count k * s.readoutKeys.length
  | .nil => by simp [RForest.sbSubstCorner, RForest.readoutKeys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.sbSubstCorner, RForest.readoutKeys, RForest.cornerNames, List.count_append,
      List.length_append]
    rw [RTree.readouts_sbSubstCorner k s t, RForest.readouts_sbSubstCorner k s rest]
    ring
end

/-! ## The grafts -/

theorem RForest.crossings_ofListS : ∀ ts : List RTree,
    (RForest.ofListS ts).crossingKeys.length = (ts.map fun t => t.crossingKeys.length).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.crossingKeys, RForest.crossings_ofListS ts]

theorem RForest.readouts_ofListS : ∀ ts : List RTree,
    (RForest.ofListS ts).readoutKeys.length = (ts.map fun t => t.readoutKeys.length).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.readoutKeys, RForest.readouts_ofListS ts]

theorem RForest.corners_ofListS : ∀ ts : List RTree,
    (RForest.ofListS ts).corners = (ts.map RTree.corners).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.corners, RForest.corners_ofListS ts]

/-- The sum of a tally over the trees of one side of a stretch. -/
def stretchSideSum (f : RTree → ℕ) (side : Bool) (fs : List (Bool × RTree)) : ℕ :=
  ((fs.filter fun g => g.1 == side).map fun g => f g.2).sum

theorem stretchSideSum_cons (f : RTree → ℕ) (side : Bool) (g : Bool × RTree) (fs : List (Bool × RTree)) :
    stretchSideSum f side (g :: fs) = (if g.1 = side then f g.2 else 0) + stretchSideSum f side fs := by
  unfold stretchSideSum
  by_cases h : g.1 = side
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

theorem stretchSideSum_add (f : RTree → ℕ) (fs : List (Bool × RTree)) :
    stretchSideSum f false fs + stretchSideSum f true fs = (fs.map fun g => f g.2).sum := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    rw [stretchSideSum_cons, stretchSideSum_cons, List.map_cons, List.sum_cons]
    cases g.1 <;> simp <;> omega

theorem stretchSideSum_left (f : RTree → ℕ) (fs : List (Bool × RTree)) :
    (((fs.filter fun g => !g.1).map Prod.snd).map f).sum = stretchSideSum f false fs := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    rw [stretchSideSum_cons, ← ih]
    cases h : g.1 <;> simp [List.filter_cons, h]

/-- **The tallies of the graft at `P_x`**: at most one crossing, and the readout and corner leaves of the trees of the
left side. -/
theorem xgR_tally (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    (xgR key p fs).crossingKeys.length ≤ 1 + stretchSideSum (fun t => t.crossingKeys.length) false fs ∧
      stretchSideSum (fun t => t.crossingKeys.length) false fs ≤ (xgR key p fs).crossingKeys.length ∧
      (xgR key p fs).readoutKeys.length = stretchSideSum (fun t => t.readoutKeys.length) false fs ∧
      (xgR key p fs).corners = stretchSideSum RTree.corners false fs := by
  rcases p with _ | p
  · simp only [xgR, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RForest.crossings_ofListS,
      RForest.readouts_ofListS, RForest.corners_ofListS]
    rw [stretchSideSum_left, stretchSideSum_left, stretchSideSum_left]
    exact ⟨by omega, le_rfl, rfl, rfl⟩
  · simp only [xgR, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RForest.crossings_ofListS,
      RForest.readouts_ofListS, RForest.corners_ofListS, List.length_cons]
    rw [stretchSideSum_left, stretchSideSum_left, stretchSideSum_left]
    exact ⟨by omega, by omega, rfl, rfl⟩

/-- **The tallies of the graft at `Q_y`**: at most one crossing for each tree of the left side with the crossings of
the trees of the right side, and their readout and corner leaves. -/
theorem ygR_tally : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (ygR fs keys nodes).crossingKeys.length ≤
        (fs.filter fun g => !g.1).length + stretchSideSum (fun t => t.crossingKeys.length) true fs ∧
      stretchSideSum (fun t => t.crossingKeys.length) true fs ≤ (ygR fs keys nodes).crossingKeys.length ∧
      (ygR fs keys nodes).readoutKeys.length = stretchSideSum (fun t => t.readoutKeys.length) true fs ∧
      (ygR fs keys nodes).corners = stretchSideSum RTree.corners true fs
  | [], _, _ => by simp [ygR, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RForest.crossingKeys,
      RForest.readoutKeys, RForest.corners, stretchSideSum]
  | g :: fs, keys, nodes => by
    rw [stretchSideSum_cons, stretchSideSum_cons, stretchSideSum_cons]
    by_cases hg : g.1 = true
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := ygR_tally fs keys nodes
      simp only [ygR, hg, ite_true, RTree.crossingKeys, RForest.crossingKeys, RTree.readoutKeys,
        RForest.readoutKeys, RTree.corners, RForest.corners, List.length_append, List.length_nil,
        List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hg' : g.1 = false := by simpa using hg
      have hlen : ((g :: fs).filter fun g => !g.1).length = (fs.filter fun g => !g.1).length + 1 := by
        simp [List.filter_cons, hg']
      rw [hlen]
      simp only [hg', Bool.false_eq_true, ite_false, zero_add]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ygR_tally fs keys.tail nodes.tail
      simp only [ygR, hg', Bool.false_eq_true, ite_false]
      cases hn : nodes.headD none with
      | none =>
        simp only [hn]
        exact ⟨by omega, h₂, h₃, h₄⟩
      | some p =>
        simp only [hn, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, List.length_cons]
        exact ⟨by omega, by omega, h₃, h₄⟩

/-! ## Items -/

mutual
/-- **The items of a tree** are two for each crossing and one for each readout leaf. -/
theorem RTree.ritems_length : ∀ t : RTree, t.ritems.length = 2 * t.crossingKeys.length + t.readoutKeys.length
  | .equality cs => by simp only [RTree.ritems, RTree.crossingKeys, RTree.readoutKeys, RForest.ritems_length cs]
  | .crossing _ _ _ c => by
    simp only [RTree.ritems, RTree.crossingKeys, RTree.readoutKeys, List.length_cons, List.length_append,
      RTree.ritems_length c, List.length_nil]
    omega
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.ritems_length : ∀ cs : RForest,
    cs.ritems.length = 2 * cs.crossingKeys.length + cs.readoutKeys.length
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.ritems, RForest.crossingKeys, RForest.readoutKeys, List.length_append,
      RTree.ritems_length t, RForest.ritems_length rest]
    omega
end

/-! ## The re-rooted trees -/

/-- **A vertex tree seen from another corner keeps its tallies**, when that corner is a corner leaf of it. -/
theorem sbRerootAt_tally (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → c.sbCname r' ∈ v.2.cornerNames) :
    (sbRerootAt c b v r').1.2.crossingKeys.length = v.2.crossingKeys.length ∧
      (sbRerootAt c b v r').1.2.readoutKeys.length = v.2.readoutKeys.length ∧
      (sbRerootAt c b v r').1.2.corners = v.2.corners := by
  unfold sbRerootAt
  by_cases h : v.1 = r'
  · simp [h]
  · simp only [if_neg h]
    have h₁ := RTree.crossings_rerootIn b (c.sbCname r') v.2 (.corner (c.sbCname v.1)) (hk h)
    have h₂ := RTree.readoutKeys_rerootIn b (c.sbCname r') v.2 (.corner (c.sbCname v.1)) (hk h)
    have h₃ := RTree.corners_rerootIn b (c.sbCname r') v.2 (.corner (c.sbCname v.1)) (hk h)
    simp only [RTree.crossingKeys, RTree.readoutKeys, RTree.corners, List.length_nil] at h₁ h₂ h₃
    exact ⟨by omega, by omega, by omega⟩

end SymPlGH.Paper.Section14Record
