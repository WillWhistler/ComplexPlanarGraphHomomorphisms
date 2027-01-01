module

public import SymPlGH.Paper.Section14RecordMoveShadedTally

/-!
# The counts of the shaded bigon on records (proof of Lemma 14.23, Table 14.count)

`SBShape r d` collects what the shaded bigon reads off the record at a configuration that applies: the two vertices of
the bigon are distinct entries of the vertex trees, the corners `P_x`, `Q_y` are corner leaves of their re-rooted
trees, once each, the corner after which a tree is re-rooted is a corner leaf of it, the hanging trees of the bigon
are in normal form and have no corner leaf, and the stretches on the four removed darts are those of the two edges of
the bigon.

Under these the shaded bigon removes two corner leaves and keeps the readout leaves and the vertex trees
(`Record.sb_treeCorners`, `Record.sb_treeReadouts`, `Record.sb_vertexTrees_length`); with at most two crossings for
each tree leaf `λ`, the program grows by at most `26λ + 3` nodes and the expressions by at most `4λ + 9` nodes
(`Record.sb_program_le`, `Record.sb_exprs_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **What the shaded bigon reads off the record** at the dart `d`. -/
structure SBShape (r : Record) (d : ℕ) : Prop where
  ix_lt : (r.sbParts d).ix < r.vertexTrees.length
  iy_lt : (r.sbParts d).iy < r.vertexTrees.length
  ix_ne : (r.sbParts d).ix ≠ (r.sbParts d).iy
  rootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
    r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames
  rootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
    r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames
  cornerP : (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1
  cornerQ : (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1
  hangFree : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.corners = 0
  hangNormal : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.Normal
  removed : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).Perm
    ((r.sbParts d).J ++ (r.sbParts d).I)

theorem sum_map_set_add {α : Type} (f : α → ℕ) : ∀ (l : List α) (i : ℕ) (a dflt : α), i < l.length →
    ((l.set i a).map f).sum + f (l.getD i dflt) = (l.map f).sum + f a
  | [], _, _, _, h => by simp at h
  | x :: l, 0, a, dflt, _ => by simp; omega
  | x :: l, i + 1, a, dflt, h => by
    have := sum_map_set_add f l i a dflt (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]
    omega

theorem list_getD_set_ne {α : Type} : ∀ (l : List α) {i j : ℕ} (a dflt : α), i ≠ j →
    (l.set i a).getD j dflt = l.getD j dflt
  | [], _, _, _, _, _ => rfl
  | x :: l, 0, 0, _, _, h => absurd rfl h
  | x :: l, 0, j + 1, _, _, _ => rfl
  | x :: l, i + 1, 0, _, _, _ => rfl
  | x :: l, i + 1, j + 1, a, dflt, h => by
    simp only [List.set_cons_succ, List.getD_cons_succ]
    exact list_getD_set_ne l a dflt (by omega)

theorem sum_filter_add {α : Type} (p : α → Bool) (g : α → ℕ) (l : List α) :
    ((l.filter p).map g).sum + ((l.filter fun a => !p a).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

theorem getD_map_snd : ∀ (l : List (ℕ × RTree)) (i : ℕ),
    (l.map Prod.snd).getD i (.equality .nil) = (l.getD i (0, .equality .nil)).2
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getD_map_snd l i

theorem getD_map_lt {α : Type} (f : α → ℕ) (l : List α) (i : ℕ) (dflt : α) (h : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i dflt) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

section Tally

variable (r : Record) (d : ℕ)

/-- The tree of the left vertex of the bigon before the move. -/
def Record.sbX : RTree := (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2

/-- The tree of the right vertex of the bigon before the move. -/
def Record.sbY : RTree := (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2

theorem Record.sb_vertexTrees : (r.sb d).vertexTrees =
    ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1)).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2) := rfl

theorem Record.sb_stretches : (r.sb d).stretches =
    (r.stretches.filter fun s => ubKeep r.graph d s.1).map fun s => (rankBelow (ubKeep r.graph d) s.1, s.2) := rfl

theorem Record.sb_vertexTrees_length : (r.sb d).vertexTrees.length = r.vertexTrees.length := by
  rw [Record.sb_vertexTrees]; simp

theorem sum_flatMap_trees (f : RTree → ℕ) : ∀ l : List (ℕ × List (Bool × RTree)),
    ((l.flatMap fun s => s.2.map Prod.snd).map f).sum = (l.map fun s => ((s.2.map Prod.snd).map f).sum).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, sum_flatMap_trees f l]

theorem sum_flatMap_trees' (f : RTree → ℕ) : ∀ l : List (ℕ × List (Bool × RTree)),
    ((l.flatMap Prod.snd).map fun g => f g.2).sum = (l.map fun s => ((s.2.map Prod.snd).map f).sum).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, sum_flatMap_trees' f l, Function.comp_def]

/-- The tallies of the stretches split into the kept stretches and the removed ones. -/
theorem Record.stretch_split (f : RTree → ℕ) :
    ((r.stretches.flatMap fun s => s.2.map Prod.snd).map f).sum =
      (((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).map f).sum +
      (((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).map fun g => f g.2).sum := by
  rw [sum_flatMap_trees, sum_flatMap_trees, sum_flatMap_trees']
  exact (sum_filter_add (fun s : ℕ × List (Bool × RTree) => ubKeep r.graph d s.1)
    (fun s => ((s.2.map Prod.snd).map f).sum) r.stretches).symm

theorem Record.trees_sum_split (r : Record) (f : RTree → ℕ) : (r.trees.map f).sum =
    ((r.vertexTrees.map Prod.snd).map f).sum + ((r.stretches.flatMap fun s => s.2.map Prod.snd).map f).sum := by
  simp only [Record.trees, List.map_append, List.sum_append]

variable {r d}

theorem Record.sb_hang_eq (h : SBShape r d) (f : RTree → ℕ) :
    (((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).map fun g => f g.2).sum =
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum :=
  (h.removed.map fun g => f g.2).sum_eq

/-- **A tally over the trees after the move**: that of the trees before, the two vertex trees and the hanging trees
of the bigon taken out and the two new trees put in. -/
theorem Record.sb_sum (h : SBShape r d) (f : RTree → ℕ) :
    ((r.sb d).trees.map f).sum + f (r.sbX d) + f (r.sbY d) +
        (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum =
      (r.trees.map f).sum + f (r.sbParts d).nx.1 + f (r.sbParts d).ny.1 := by
  have hv : ((r.sb d).vertexTrees.map Prod.snd) =
      (((r.vertexTrees.map Prod.snd).set (r.sbParts d).ix (r.sbParts d).nx.1).set (r.sbParts d).iy (r.sbParts d).ny.1) := by
    rw [Record.sb_vertexTrees, List.map_map, List.map_set, List.map_set]
    rfl
  have hs : (((r.sb d).stretches.flatMap fun s => s.2.map Prod.snd).map f).sum =
      (((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).map f).sum := by
    rw [Record.sb_stretches, List.flatMap_map]
  have h₁ := sum_map_set_add f ((r.vertexTrees.map Prod.snd).set (r.sbParts d).ix (r.sbParts d).nx.1) (r.sbParts d).iy (r.sbParts d).ny.1 (.equality .nil)
    (by simpa using h.iy_lt)
  have h₂ := sum_map_set_add f (r.vertexTrees.map Prod.snd) (r.sbParts d).ix (r.sbParts d).nx.1 (.equality .nil) (by simpa using h.ix_lt)
  have hgy : ((r.vertexTrees.map Prod.snd).set (r.sbParts d).ix (r.sbParts d).nx.1).getD (r.sbParts d).iy (.equality .nil) = r.sbY d := by
    rw [list_getD_set_ne _ _ _ h.ix_ne, getD_map_snd]
    rfl
  have hgx : (r.vertexTrees.map Prod.snd).getD (r.sbParts d).ix (.equality .nil) = r.sbX d := by
    rw [getD_map_snd]
    rfl
  rw [hgy] at h₁
  rw [hgx] at h₂
  have hsp := Record.stretch_split r d f
  have hrem := Record.sb_hang_eq h f
  rw [Record.trees_sum_split, Record.trees_sum_split, hv, hs]
  omega

/-- The tally of the hanging trees of the bigon and the two vertex trees is at most the tally of all trees. -/
theorem Record.sb_hang_le (h : SBShape r d) (f : RTree → ℕ) :
    (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum + f (r.sbX d) + f (r.sbY d) ≤
      (r.trees.map f).sum := by
  set L := (r.vertexTrees.map Prod.snd).map f with hL
  have hlx : (r.sbParts d).ix < L.length := by simpa [hL] using h.ix_lt
  have hly : (r.sbParts d).iy < L.length := by simpa [hL] using h.iy_lt
  have gx : L.getD (r.sbParts d).ix 0 = f (r.sbX d) := by
    rw [hL, getD_map_lt f _ _ (.equality .nil) (by simpa using h.ix_lt), getD_map_snd]; rfl
  have gy : L.getD (r.sbParts d).iy 0 = f (r.sbY d) := by
    rw [hL, getD_map_lt f _ _ (.equality .nil) (by simpa using h.iy_lt), getD_map_snd]; rfl
  have e₀ : (L.set (r.sbParts d).ix 0).sum + f (r.sbX d) = L.sum := by
    have := sum_map_set_add id L (r.sbParts d).ix 0 0 hlx
    simp only [List.map_id, id_eq] at this
    rw [gx] at this
    omega
  have e₁ : ((L.set (r.sbParts d).ix 0).set (r.sbParts d).iy 0).sum + f (r.sbY d) = (L.set (r.sbParts d).ix 0).sum := by
    have := sum_map_set_add id (L.set (r.sbParts d).ix 0) (r.sbParts d).iy 0 0 (by simpa using hly)
    simp only [List.map_id, id_eq] at this
    rw [list_getD_set_ne _ _ _ h.ix_ne, gy] at this
    omega
  have hsp := Record.stretch_split r d f
  have hrem := Record.sb_hang_eq h f
  rw [Record.trees_sum_split, ← hL]
  omega

end Tally

section New

variable {r : Record} {d : ℕ}

/-- The tree of the left vertex before its normal form. -/
def Record.sbTx (r : Record) (d : ℕ) : RTree :=
  RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2

/-- The tree of the right vertex before its normal form. -/
def Record.sbTy (r : Record) (d : ℕ) : RTree :=
  RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2

theorem stretchSideSum_corners_zero {fs : List (Bool × RTree)} (h : ∀ g ∈ fs, g.2.corners = 0) (side : Bool) :
    stretchSideSum RTree.corners side fs = 0 := by
  unfold stretchSideSum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact h g (List.mem_filter.mp hg).1

theorem Record.sb_tx_tally (h : SBShape r d) :
    (r.sbTx d).corners + 1 = (r.sbX d).corners ∧
      (r.sbTx d).readoutKeys.length = (r.sbX d).readoutKeys.length +
        stretchSideSum (fun t => t.readoutKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      (r.sbTx d).crossingKeys.length ≤ (r.sbX d).crossingKeys.length + 1 +
        stretchSideSum (fun t => t.crossingKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨v₁, v₂, v₃⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootX
  obtain ⟨g₁, -, g₃, g₄⟩ := xgR_tally (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
    rfl
  have hc0 : (r.sbParts d).xg.corners = 0 := by rw [hx, g₄]; exact stretchSideSum_corners_zero h.hangFree false
  have c₁ := RTree.corners_substCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg hc0
    (r.sbParts d).vx.1.2
  have c₂ := RTree.readouts_sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
  have c₃ := RTree.crossings_sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
  rw [h.cornerP, one_mul] at c₂ c₃
  rw [h.cornerP] at c₁
  rw [← hx] at g₁ g₃
  have e₁ : (r.sbParts d).vx.1.2.crossingKeys.length = (r.sbX d).crossingKeys.length := v₁
  have e₂ : (r.sbParts d).vx.1.2.readoutKeys.length = (r.sbX d).readoutKeys.length := v₂
  have e₃ : (r.sbParts d).vx.1.2.corners = (r.sbX d).corners := v₃
  unfold Record.sbTx
  refine ⟨by omega, by rw [c₂, e₂, g₃], by omega⟩

theorem Record.sb_ty_tally (h : SBShape r d) :
    (r.sbTy d).corners + 1 = (r.sbY d).corners ∧
      (r.sbTy d).readoutKeys.length = (r.sbY d).readoutKeys.length +
        stretchSideSum (fun t => t.readoutKeys.length) true ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      (r.sbTy d).crossingKeys.length ≤ (r.sbY d).crossingKeys.length +
        (((r.sbParts d).J ++ (r.sbParts d).I).filter fun g => !g.1).length +
        stretchSideSum (fun t => t.crossingKeys.length) true ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨v₁, v₂, v₃⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootY
  obtain ⟨g₁, -, g₃, g₄⟩ := ygR_tally ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  have hy : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
  have hc0 : (r.sbParts d).yg.corners = 0 := by rw [hy, g₄]; exact stretchSideSum_corners_zero h.hangFree true
  have c₁ := RTree.corners_substCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg hc0
    (r.sbParts d).vy.1.2
  have c₂ := RTree.readouts_sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
  have c₃ := RTree.crossings_sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
  rw [h.cornerQ, one_mul] at c₂ c₃
  rw [h.cornerQ] at c₁
  rw [← hy] at g₁ g₃
  have e₁ : (r.sbParts d).vy.1.2.crossingKeys.length = (r.sbY d).crossingKeys.length := v₁
  have e₂ : (r.sbParts d).vy.1.2.readoutKeys.length = (r.sbY d).readoutKeys.length := v₂
  have e₃ : (r.sbParts d).vy.1.2.corners = (r.sbY d).corners := v₃
  unfold Record.sbTy
  refine ⟨by omega, by rw [c₂, e₂, g₃], by omega⟩

theorem Record.sb_nx_counts (r : Record) (d : ℕ) :
    (r.sbParts d).nx.2.1.1.length + 3 * (r.sbParts d).nx.1.crossingKeys.length ≤
        (r.sbParts d).sLL.2.length + 3 * (r.sbTx d).crossingKeys.length ∧
      (r.sbParts d).nx.2.2.length + (r.sbParts d).nx.1.crossingKeys.length ≤ (r.sbTx d).crossingKeys.length ∧
      (r.sbParts d).nx.1.corners = (r.sbTx d).corners ∧
      (r.sbParts d).nx.1.readoutKeys.length = (r.sbTx d).readoutKeys.length := by
  obtain ⟨h₁, -, -, h₄, -, h₆, h₇⟩ := RTree.norm_counts (r.sbTx d) ((r.sbParts d).sLL.2,
    2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
  exact ⟨h₁, h₄, h₆, h₇⟩

theorem Record.sb_ny_counts (r : Record) (d : ℕ) :
    (r.sbParts d).ny.2.1.1.length + 3 * (r.sbParts d).ny.1.crossingKeys.length ≤
        (r.sbParts d).nx.2.1.1.length + 3 * (r.sbTy d).crossingKeys.length ∧
      (r.sbParts d).ny.2.2.length + (r.sbParts d).ny.1.crossingKeys.length ≤ (r.sbTy d).crossingKeys.length ∧
      (r.sbParts d).ny.1.corners = (r.sbTy d).corners ∧
      (r.sbParts d).ny.1.readoutKeys.length = (r.sbTy d).readoutKeys.length := by
  obtain ⟨h₁, -, -, h₄, -, h₆, h₇⟩ := RTree.norm_counts (r.sbTy d) (r.sbParts d).nx.2.1
  exact ⟨h₁, h₄, h₆, h₇⟩

end New

section Counts

variable {r : Record} {d : ℕ}

theorem stretchSideSum_le_sum (f : RTree → ℕ) (side : Bool) (fs : List (Bool × RTree)) :
    stretchSideSum f side fs ≤ (fs.map fun g => f g.2).sum := by
  have := stretchSideSum_add f fs
  cases side <;> omega

/-- **The shaded bigon removes the two corner leaves of its corners.** -/
theorem Record.sb_treeCorners (h : SBShape r d) : (r.sb d).treeCorners + 2 = r.treeCorners := by
  have hs := Record.sb_sum h RTree.corners
  obtain ⟨x₁, -⟩ := Record.sb_tx_tally h
  obtain ⟨y₁, -⟩ := Record.sb_ty_tally h
  obtain ⟨-, -, nx₃, -⟩ := Record.sb_nx_counts r d
  obtain ⟨-, -, ny₃, -⟩ := Record.sb_ny_counts r d
  have h0 : (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.corners).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact h.hangFree g hg
  unfold Record.treeCorners
  omega

/-- **The shaded bigon keeps the readout leaves.** -/
theorem Record.sb_treeReadouts (h : SBShape r d) : (r.sb d).treeReadouts = r.treeReadouts := by
  have hs := Record.sb_sum h fun t => t.readoutKeys.length
  obtain ⟨-, x₂, -⟩ := Record.sb_tx_tally h
  obtain ⟨-, y₂, -⟩ := Record.sb_ty_tally h
  obtain ⟨-, -, -, nx₄⟩ := Record.sb_nx_counts r d
  obtain ⟨-, -, -, ny₄⟩ := Record.sb_ny_counts r d
  have hside := stretchSideSum_add (fun t => t.readoutKeys.length) ((r.sbParts d).J ++ (r.sbParts d).I)
  have hR : r.treeReadouts = (r.trees.map fun t => t.readoutKeys.length).sum := rfl
  have hR' : (r.sb d).treeReadouts = ((r.sb d).trees.map fun t => t.readoutKeys.length).sum := rfl
  omega

/-- **The shaded bigon removes two tree leaves.** -/
theorem Record.sb_treeLeaves (h : SBShape r d) : (r.sb d).treeLeaves + 2 = r.treeLeaves := by
  rw [Record.treeLeaves_eq, Record.treeLeaves_eq, Record.sb_treeReadouts h]
  have := Record.sb_treeCorners h
  omega

/-- The hanging trees of the bigon, in normal form, have fewer crossings than twice their leaves, one less for each. -/
theorem Record.sb_hang_crossings (h : SBShape r d) :
    (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.crossingKeys.length).sum +
        ((r.sbParts d).J ++ (r.sbParts d).I).length ≤ 2 * r.treeLeaves := by
  have key : ∀ fs : List (Bool × RTree), (∀ g ∈ fs, g.2.Normal) →
      (fs.map fun g => g.2.crossingKeys.length).sum + fs.length ≤ 2 * (fs.map fun g => g.2.leaves).sum := by
    intro fs hfs
    induction fs with
    | nil => simp
    | cons g fs ih =>
      have h₁ := (hfs g List.mem_cons_self).crossings_le
      have h₂ := ih fun g' hg' => hfs g' (List.mem_cons_of_mem _ hg')
      simp only [RTree.crossings] at h₁
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h₁ := key _ h.hangNormal
  have h₂ := Record.sb_hang_le h RTree.leaves
  unfold Record.treeLeaves
  omega

/-- **The program of the shaded bigon** grows by at most `26λ + 3` nodes, `λ` the tree leaves, when the trees have
at most two crossings for each leaf. -/
theorem Record.sb_program_le (h : SBShape r d) (hcr : r.treeCrossings ≤ 2 * r.treeLeaves) :
    (r.sb d).programNodes ≤ r.programNodes + 26 * r.treeLeaves + 3 := by
  have hI : (r.sbParts d).sI.2.length ≤ r.program.length + 2 * (stretchContour (r.sbParts d).I).length := pushAll_length _ _
  have hL : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sI.2.length +
      2 * ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum := (leftNodes_length _ _).1
  have hLn : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := (leftNodes_length _ _).2
  have hLL : (r.sbParts d).sLL.2.length ≤ (r.sbParts d).sL.2.length + 2 * (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)).length :=
    pushAll_length _ _
  have hfm : (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)).length ≤ (r.sbParts d).sL.1.length := by
    rw [List.length_map]; exact List.length_filterMap_le _ _
  obtain ⟨nx₁, -⟩ := Record.sb_nx_counts r d
  obtain ⟨ny₁, -⟩ := Record.sb_ny_counts r d
  obtain ⟨-, -, tx₃⟩ := Record.sb_tx_tally h
  obtain ⟨-, -, ty₃⟩ := Record.sb_ty_tally h
  have hcon : ∀ fs : List (Bool × RTree), (fs.map fun f => f.2.contour.length).sum =
      2 * (fs.map fun g => g.2.crossingKeys.length).sum + (fs.map fun g => g.2.readoutKeys.length).sum := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, RTree.contour_length, RTree.ritems_length] at ih ⊢
      omega
  have hcI : (stretchContour (r.sbParts d).I).length = ((r.sbParts d).I.map fun f => f.2.contour.length).sum := by
    unfold stretchContour
    simp [List.length_flatMap]
  have hsubI : ((r.sbParts d).I.map fun f => f.2.contour.length).sum ≤ (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.contour.length).sum := by
    simp [List.map_append, List.sum_append]
  have hsubL : ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum ≤
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.contour.length).sum := by
    have := sum_filter_add (fun f : Bool × RTree => !f.1) (fun f => f.2.contour.length) ((r.sbParts d).J ++ (r.sbParts d).I)
    omega
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤ ((r.sbParts d).J ++ (r.sbParts d).I).length := List.length_filter_le _ _
  have hcJI := hcon ((r.sbParts d).J ++ (r.sbParts d).I)
  have hsC := stretchSideSum_le_sum (fun t => t.crossingKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I)
  have hsC' := stretchSideSum_le_sum (fun t => t.crossingKeys.length) true ((r.sbParts d).J ++ (r.sbParts d).I)
  have hside := stretchSideSum_add (fun t => t.crossingKeys.length) ((r.sbParts d).J ++ (r.sbParts d).I)
  have hcross := Record.sb_hang_le h fun t => t.crossingKeys.length
  have hread := Record.sb_hang_le h fun t => t.readoutKeys.length
  have hhc := Record.sb_hang_crossings h
  have hleaves := Record.treeLeaves_eq r
  have hC : r.treeCrossings = (r.trees.map fun t => t.crossingKeys.length).sum := rfl
  have hR : r.treeReadouts = (r.trees.map fun t => t.readoutKeys.length).sum := rfl
  show (r.sbParts d).ny.2.1.1.length ≤ r.program.length + 26 * r.treeLeaves + 3
  omega

/-- **The expressions of the shaded bigon** grow by at most `4λ + 9` nodes, `λ` the tree leaves, when the trees have
at most two crossings for each leaf. -/
theorem Record.sb_exprs_le (h : SBShape r d) (hcr : r.treeCrossings ≤ 2 * r.treeLeaves) :
    (r.sb d).exprNodes ≤ r.exprNodes + 4 * r.treeLeaves + 9 := by
  have he := Record.sb_exprs_length r d
  have hst : (NormStep.stubs (r.sbParts d).steps).length ≤ (r.sbParts d).steps.length := by
    unfold NormStep.stubs
    exact List.length_filterMap_le _ _
  have hsteps : (r.sbParts d).steps.length = (r.sbParts d).nx.2.2.length + (r.sbParts d).ny.2.2.length := by
    simp [SBParts.steps]
  obtain ⟨-, nx₂, -⟩ := Record.sb_nx_counts r d
  obtain ⟨-, ny₂, -⟩ := Record.sb_ny_counts r d
  obtain ⟨-, -, tx₃⟩ := Record.sb_tx_tally h
  obtain ⟨-, -, ty₃⟩ := Record.sb_ty_tally h
  have hsC := stretchSideSum_le_sum (fun t => t.crossingKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I)
  have hside := stretchSideSum_add (fun t => t.crossingKeys.length) ((r.sbParts d).J ++ (r.sbParts d).I)
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤ ((r.sbParts d).J ++ (r.sbParts d).I).length := List.length_filter_le _ _
  have hcross := Record.sb_hang_le h fun t => t.crossingKeys.length
  have hhc := Record.sb_hang_crossings h
  have hC : r.treeCrossings = (r.trees.map fun t => t.crossingKeys.length).sum := rfl
  unfold Record.exprNodes
  omega

end Counts

end SymPlGH.Paper.Section14Record
