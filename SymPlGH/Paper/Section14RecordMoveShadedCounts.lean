module

public import SymPlGH.Paper.Section14RecordMoveShaded
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The counts of the shaded bigon on records (proof of Lemma 14.23)

The shaded bigon always returns a record (`Record.shadedBigon_isSome`); its dart code is the code of the survivors
(`ubCode`), its exponent drops by one, and its expressions grow by the eight nodes of the merged content and one
closing for each crossing that the normal form removes (`Record.shadedBigon_exprs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem mergedNodes_length (n c₁ k₁ c₂ k₂ : ℕ) (pL pI : Option ℕ) (lL lI m : ℕ) :
    (mergedNodes n c₁ k₁ c₂ k₂ pL pI lL lI m).length = 8 := by
  cases pL <;> cases pI <;> rfl

theorem stubCloses_length (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ), (stubCloses ws l its a n).1.length = l.length
  | [], _, _, _ => rfl
  | (key, p, inv) :: rest, its, a, n => by
    simp only [stubCloses, List.length_cons, stubCloses_length ws rest]

theorem Record.shadedBigon_isSome (r : Record) (d : ℕ) : (r.shadedBigon d).isSome := rfl

/-- The record after the shaded bigon. -/
def Record.sb (r : Record) (d : ℕ) : Record := (r.shadedBigon d).get (r.shadedBigon_isSome d)

theorem Record.sb_eq (r : Record) (d : ℕ) : r.shadedBigon d = some (r.sb d) := by
  simp [Record.sb]

theorem Record.sb_graph (r : Record) (d : ℕ) : (r.sb d).graph = ubCode r.graph d := rfl

theorem Record.sb_q (r : Record) (d : ℕ) : (r.sb d).q = r.q - 1 := rfl

/-! ## Corner leaves -/

mutual
theorem RTree.corners_eq_length : ∀ t : RTree, t.corners = t.cornerNames.length
  | .equality cs => by simp only [RTree.corners, RTree.cornerNames, RForest.corners_eq_length cs]
  | .crossing _ _ _ c => by simp only [RTree.corners, RTree.cornerNames, RTree.corners_eq_length c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.corners_eq_length : ∀ cs : RForest, cs.corners = cs.cornerNames.length
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.corners, RForest.cornerNames, List.length_append, RTree.corners_eq_length t,
      RForest.corners_eq_length rest]
end

mutual
/-- **A corner-free tree in place of a corner leaf** removes as many corner leaves as the leaf occurs. -/
theorem RTree.corners_substCorner (k : ℕ) (s : RTree) (hs : s.corners = 0) :
    ∀ t : RTree, (RTree.sbSubstCorner k s t).corners + t.cornerNames.count k = t.corners
  | .equality cs => by
    simp only [RTree.sbSubstCorner, RTree.corners, RTree.cornerNames]
    exact RForest.corners_substCorner k s hs cs
  | .crossing key p inv c => by
    simp only [RTree.sbSubstCorner, RTree.corners, RTree.cornerNames]
    exact RTree.corners_substCorner k s hs c
  | .readout _ _ _ _ => by simp [RTree.sbSubstCorner, RTree.corners, RTree.cornerNames]
  | .corner c => by
    by_cases h : c = k
    · subst h; simp [RTree.sbSubstCorner, RTree.corners, RTree.cornerNames, hs]
    · simp [RTree.sbSubstCorner, RTree.corners, RTree.cornerNames, h, List.count_cons, Ne.symm h]

theorem RForest.corners_substCorner (k : ℕ) (s : RTree) (hs : s.corners = 0) :
    ∀ cs : RForest, (cs.sbSubstCorner k s).corners + cs.cornerNames.count k = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.sbSubstCorner, RForest.corners, RForest.cornerNames, List.count_append]
    have h₁ := RTree.corners_substCorner k s hs t
    have h₂ := RForest.corners_substCorner k s hs rest
    omega
end

mutual
/-- **Re-rooting at a corner leaf** trades that leaf for the attached tree. -/
theorem RTree.corners_rerootIn (b k : ℕ) :
    ∀ (t H : RTree), k ∈ t.cornerNames → (t.rerootIn b k H).corners + 1 = t.corners + H.corners
  | .equality cs, H, hk => by
    simp only [RTree.rerootIn, RTree.corners]
    have := RForest.corners_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, hk => by
    simp only [RTree.rerootIn, RTree.corners]
    have := RTree.corners_rerootIn b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.corners] using this
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner c, H, _ => by simp [RTree.rerootIn, RTree.corners]; omega

theorem RForest.corners_rerootIn (b k : ℕ) :
    ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
      (cs.rerootIn b k H pre).corners + 1 = cs.corners + H.corners + (pre.map RTree.corners).sum
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    by_cases ht : k ∈ t.cornerNames
    · rw [if_pos ht, RTree.corners_rerootIn b k t _ ht]
      simp only [RTree.corners, RForest.corners_ofTrees, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, RForest.sum_trees_corners, List.map_reverse, List.sum_reverse, RForest.corners]
      omega
    · rw [if_neg ht]
      have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk; exact hk.resolve_left ht
      rw [RForest.corners_rerootIn b k rest H (t :: pre) hr]
      simp only [List.map_cons, List.sum_cons, RForest.corners]
      omega
end

/-! ## The expressions -/

/-- **The expressions of the shaded bigon** grow by the eight nodes of the merged content and one closing for each
crossing that the normal form removes. -/
theorem Record.sb_exprs_length (r : Record) (d : ℕ) :
    (r.sb d).exprs.length = r.exprs.length + 8 + (NormStep.stubs (r.sbParts d).steps).length := by
  simp only [Record.sb, Record.shadedBigon, Option.get_some, List.length_append, mergedNodes_length,
    stubCloses_length]

/-! ## The program -/

theorem pushNodeS_length (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    (pushNodeS ws acc p inv).2.length ≤ ws.length + 2 := by
  rcases acc with _ | P <;> cases inv <;> simp [pushNodeS]

theorem pushAll_length (ws : WordProgram) : ∀ l : List (ℕ × Bool), (pushAll ws l).2.length ≤ ws.length + 2 * l.length
  | [] => by simp [pushAll]
  | x :: xs => by
    have h₁ := pushAll_length ws xs
    have h₂ := pushNodeS_length (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    simp only [pushAll, List.length_cons]
    omega

theorem leftNodes_length : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    (leftNodes ws fs).2.length ≤ ws.length + 2 * ((fs.filter fun f => !f.1).map fun f => f.2.contour.length).sum ∧
      (leftNodes ws fs).1.length = (fs.filter fun f => !f.1).length
  | ws, [] => by simp [leftNodes]
  | ws, f :: fs => by
    by_cases hf : f.1 = true
    · simp only [leftNodes, hf, ite_true, List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false]
      exact leftNodes_length ws fs
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨h₁, h₂⟩ := leftNodes_length (stringNode ws f.2.contour).2 fs
      have h₃ := pushAll_length ws f.2.contour
      simp only [leftNodes, hf', Bool.false_eq_true, ite_false, List.filter_cons, Bool.not_false, ite_true,
        List.map_cons, List.sum_cons, List.length_cons, stringNode] at h₁ h₂ ⊢
      exact ⟨by omega, by omega⟩

/-- **The program of the shaded bigon** grows by at most two nodes for each item of the strings it writes and three
nodes for each crossing of the two new trees. -/
theorem Record.sb_program_length (r : Record) (d : ℕ) :
    (r.sb d).program.length ≤ r.program.length + 2 * (stretchContour (r.sbParts d).I).length +
      2 * ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum +
      2 * (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length +
      3 * (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).crossingKeys.length +
      3 * (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).crossingKeys.length := by
  show (r.sbParts d).ny.2.1.1.length ≤ _
  have hI : (r.sbParts d).sI.2.length ≤ r.program.length + 2 * (stretchContour (r.sbParts d).I).length :=
    pushAll_length _ _
  have hL : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sI.2.length +
      2 * ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum :=
    (leftNodes_length _ _).1
  have hLn : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length :=
    (leftNodes_length _ _).2
  have hLL : (r.sbParts d).sLL.2.length ≤ (r.sbParts d).sL.2.length +
      2 * (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)).length := pushAll_length _ _
  have hfm : (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)).length ≤ (r.sbParts d).sL.1.length := by
    rw [List.length_map]; exact List.length_filterMap_le _ _
  have hx : (r.sbParts d).nx.2.1.1.length + 3 * (r.sbParts d).nx.1.crossingKeys.length ≤
      (r.sbParts d).sLL.2.length + 3 * (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).crossingKeys.length := (RTree.norm_counts _ _).1
  have hy : (r.sbParts d).ny.2.1.1.length + 3 * (r.sbParts d).ny.1.crossingKeys.length ≤
      (r.sbParts d).nx.2.1.1.length + 3 * (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).crossingKeys.length := (RTree.norm_counts _ _).1
  omega

/-! ## Contours and items -/

mutual
/-- **The contour of a tree has one entry for each of its items.** -/
theorem RTree.contour_length : ∀ t : RTree, t.contour.length = t.ritems.length
  | .equality cs => by simp only [RTree.contour, RTree.ritems, RForest.contour_length cs]
  | .crossing _ _ _ c => by
    simp only [RTree.contour, RTree.ritems, List.length_cons, List.length_append, RTree.contour_length c,
      List.length_nil]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.contour_length : ∀ cs : RForest, cs.contour.length = cs.ritems.length
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.contour, RForest.ritems, List.length_append, RTree.contour_length t,
      RForest.contour_length rest]
end

theorem stretchContour_length (fs : List (Bool × RTree)) :
    (stretchContour fs).length = (stretchItemsOf fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [stretchContour, stretchItemsOf, List.flatMap_cons, List.length_append] at ih ⊢
    rw [RTree.contour_length, ih]

end SymPlGH.Paper.Section14Record
