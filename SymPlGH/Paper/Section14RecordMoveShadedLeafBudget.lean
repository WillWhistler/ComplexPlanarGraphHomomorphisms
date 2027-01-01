module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedLeafCounts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBounds

/-!
# The budget of the shaded doubled leaf (proof of Lemma 14.23, Table 14.count)

The pieces of the face `W` that the operation rotates and closes are items of `W`, so each has at most the items of
all faces (`Record.slY₀_le`, `Record.slSegU_le`, `Record.slSegR_le`); the stretches on the two edges of the leaf are
two of the removed stretches, so their items together are at most the contours of the hanging trees of the bigon
(`Record.slA_add_slBs_le`); the program of the normal forms grows by two nodes for each item of the strings it writes
and three for each crossing of the two trees before their normal forms (`Record.sl_program_length`); the crossings of
these two trees are those of the two vertex trees and of the hanging trees, with one more for the graft at `P_x` and
one for each tree of the left side (`Record.sl_tx_tally`, `Record.sl_ty_tally`). With the trees in normal form
(at most two crossings for each leaf, one less for each hanging tree) and keyed items, the program grows by at most
`75λ + 29` nodes and the expressions by at most `228λ + 74`, for `λ` the tree leaves (`shadedLeafOp_budget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Lists of entries -/

section Lists

variable {α : Type}

theorem length_le_flatten_of_mem : ∀ {L : List (List α)} {x : List α}, x ∈ L → x.length ≤ L.flatten.length
  | a :: L, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have := length_le_flatten_of_mem hx
      simp only [List.flatten_cons, List.length_append]
      omega

theorem getD_length_le_flatten : ∀ (L : List (List α)) (i : ℕ), (L.getD i []).length ≤ L.flatten.length
  | [], i => by simp
  | a :: L, 0 => by simp
  | a :: L, i + 1 => by
    have := getD_length_le_flatten L i
    simp only [List.getD_cons_succ, List.flatten_cons, List.length_append]
    omega

theorem getLastD_length_le_flatten (L : List (List α)) : (L.getLastD []).length ≤ L.flatten.length := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L', b, rfl⟩
  · simp
  · simp

theorem drop_flatten_length_le : ∀ (L : List (List α)) (k : ℕ), (L.drop k).flatten.length ≤ L.flatten.length
  | [], k => by simp
  | a :: L, 0 => le_rfl
  | a :: L, k + 1 => by
    have := drop_flatten_length_le L k
    simp only [List.drop_succ_cons, List.flatten_cons, List.length_append]
    omega

theorem reverse_flatten_length (L : List (List α)) : L.reverse.flatten.length = L.flatten.length := by
  simp [List.length_flatten, List.sum_reverse]

theorem rotate_flatten_length (L : List (List α)) (k : ℕ) : (L.rotate k).flatten.length = L.flatten.length := by
  simp only [List.length_flatten]
  exact ((List.rotate_perm L k).map List.length).sum_eq

end Lists

/-! ## The pieces of `W` -/

section Pieces

variable (r : Record) (d : ℕ)

theorem Record.slW_items : (r.slW d).2.1.flatten.length ≤ r.allItems.length := by
  unfold Record.slW
  by_cases hi : Section14Record.faceOf r (r.graph.L d) < r.faces.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hm := List.getElem_mem hi
    unfold Record.allItems
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem Record.slEn_items : (r.slEn d).flatten.length = (r.slW d).2.1.flatten.length := by
  unfold Record.slEn endAt
  exact rotate_flatten_length _ _

theorem Record.slY₀_le : (r.slY₀ d).length ≤ r.allItems.length := by
  unfold Record.slY₀
  rw [reverse_flatten_length]
  exact (drop_flatten_length_le _ _).trans (Record.slW_items r d)

theorem Record.slSegU_le : (r.slSegU d).length ≤ r.allItems.length := by
  unfold Record.slSegU
  rw [List.length_drop]
  have := getLastD_length_le_flatten (r.slEn d)
  have := Record.slEn_items r d
  have := Record.slW_items r d
  omega

theorem Record.slSegR_le : (r.slSegR d).length ≤ r.allItems.length := by
  unfold Record.slSegR
  rw [List.length_drop]
  have := getD_length_le_flatten (r.slEn d) ((r.slEn d).length - 2)
  have := Record.slEn_items r d
  have := Record.slW_items r d
  omega

end Pieces

/-! ## The stretches on the edges of the leaf -/

section Stretches

variable {β : Type} (g : β → ℕ) (keep : ℕ → Bool)

theorem lookup_getD_le (dflt : β) (hg : g dflt = 0) {a : ℕ} (ha : keep a = false) :
    ∀ l : List (ℕ × β), g ((l.lookup a).getD dflt) ≤ ((l.filter fun s => !keep s.1).map fun s => g s.2).sum
  | [] => by simp [hg]
  | (k, v) :: l => by
    have ih := lookup_getD_le dflt hg ha l
    by_cases hk : a = k
    · subst hk
      simp [List.lookup_cons_self, ha]
    · have hb : (a == k) = false := by simpa using hk
      simp only [List.lookup_cons, hb, List.filter_cons]
      split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

theorem lookup_pair_le (dflt : β) (hg : g dflt = 0) {a b : ℕ} (hab : a ≠ b) (ha : keep a = false)
    (hb : keep b = false) : ∀ l : List (ℕ × β),
    g ((l.lookup a).getD dflt) + g ((l.lookup b).getD dflt) ≤ ((l.filter fun s => !keep s.1).map fun s => g s.2).sum
  | [] => by simp [hg]
  | (k, v) :: l => by
    have ih := lookup_pair_le dflt hg hab ha hb l
    have ia := lookup_getD_le g keep dflt hg ha l
    have ib := lookup_getD_le g keep dflt hg hb l
    by_cases hka : a = k
    · subst hka
      have hb' : (b == a) = false := by simpa using Ne.symm hab
      simp only [List.lookup_cons_self, List.lookup_cons, hb', List.filter_cons, ha, Bool.not_false, ite_true, List.map_cons,
        List.sum_cons, Option.getD_some]
      omega
    · by_cases hkb : b = k
      · subst hkb
        have ha' : (a == b) = false := by simpa using hab
        simp only [List.lookup_cons_self, List.lookup_cons, ha', List.filter_cons, hb, Bool.not_false, ite_true, List.map_cons,
          List.sum_cons, Option.getD_some]
        omega
      · have ha' : (a == k) = false := by simpa using hka
        have hb' : (b == k) = false := by simpa using hkb
        simp only [List.lookup_cons, ha', hb', List.filter_cons]
        split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

end Stretches

theorem stretchItemsOf_length (fs : List (Bool × RTree)) :
    (stretchItemsOf fs).length = (fs.map fun g => g.2.contour.length).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [stretchItemsOf, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, RTree.contour_length]

theorem sum_stretchItems_flatMap : ∀ L : List (ℕ × List (Bool × RTree)),
    (L.map fun s => (stretchItemsOf s.2).length).sum = ((L.flatMap Prod.snd).map fun g => g.2.contour.length).sum
  | [] => rfl
  | s :: L => by
    have ih := sum_stretchItems_flatMap L
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      stretchItemsOf_length] at ih ⊢
    omega

variable {r : Record} {d : ℕ}

/-- **The stretches on the two edges of the leaf** are two of the removed stretches: their items together are at
most the contours of the hanging trees of the bigon. -/
theorem Record.slA_add_slBs_le (h : SLShape r d) (hLR : r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d))
    (hne : d ≠ r.graph.R (r.graph.L d)) :
    (r.slA d).length + (r.slBs d).length ≤ (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.contour.length).sum := by
  have k₁ : ubKeep r.graph d (r.graph.R (r.graph.L d)) = false := by
    unfold ubKeep DartCode.F; simp [hLR]
  have k₂ : ubKeep r.graph d d = false := by unfold ubKeep; simp
  have := lookup_pair_le (fun fs : List (Bool × RTree) => (stretchItemsOf fs).length) (ubKeep r.graph d) [] rfl
    (Ne.symm hne) k₁ k₂ r.stretches
  have e := sum_stretchItems_flatMap (r.stretches.filter fun s => !ubKeep r.graph d s.1)
  rw [(h.removed.map fun g => g.2.contour.length).sum_eq] at e
  unfold Record.slA Record.slBs
  omega

/-! ## The program of the normal forms -/

/-- **The program of the normal forms** grows by at most two nodes for each item of the strings it writes and three
nodes for each crossing of the two trees before their normal forms; the steps of the normal forms are at most these
crossings. -/
theorem Record.sl_program_length (r : Record) (d : ℕ) :
    (r.slProgram d).length ≤ r.program.length + 2 * (stretchContour (r.sbParts d).I).length +
      2 * ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum +
      2 * (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length +
      3 * (r.slTx d).crossingKeys.length + 3 * (r.slTy d).crossingKeys.length ∧
    (r.slParts d).steps.length ≤ (r.slTx d).crossingKeys.length + (r.slTy d).crossingKeys.length := by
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
  obtain ⟨x₁, -, -, x₄, -⟩ := RTree.norm_counts (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
  obtain ⟨y₁, -, -, y₄, -⟩ := RTree.norm_counts (r.slTy d) (r.slParts d).nx.2.1
  dsimp only at x₁
  rw [← Record.slParts_nx] at x₁ x₄
  rw [← Record.slParts_ny] at y₁ y₄
  have hs : (r.slParts d).steps.length = (r.slParts d).nx.2.2.length + (r.slParts d).ny.2.2.length := by
    simp [SBParts.steps]
  refine ⟨?_, by omega⟩
  show (r.slParts d).ny.2.1.1.length ≤ _
  omega

/-! ## The crossings of the two trees -/

theorem closedWith_crossings (t g : RTree) :
    (closedWith t g).crossingKeys.length = t.crossingKeys.length + g.crossingKeys.length := by
  simp [closedWith, RTree.crossingKeys, RForest.crossingKeys]

theorem closedWith_readouts (t g : RTree) :
    (closedWith t g).readoutKeys.length = t.readoutKeys.length + g.readoutKeys.length := by
  simp [closedWith, RTree.readoutKeys, RForest.readoutKeys]

/-- **The tree of the end `x` before its normal form**: the crossings of the vertex tree and of the trees of the left
side, with one more, and their readout leaves. -/
theorem Record.sl_tx_tally (h : SLShape r d)
    (hcx : r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) :
    (r.slTx d).crossingKeys.length ≤ (r.sbX d).crossingKeys.length + 1 +
        stretchSideSum (fun t => t.crossingKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      (r.slTx d).readoutKeys.length = (r.sbX d).readoutKeys.length +
        stretchSideSum (fun t => t.readoutKeys.length) false ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨v₁, v₂, -⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootX
  obtain ⟨g₁, -, g₃, -⟩ := xgR_tally (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [← hx] at g₁ g₃
  have e₁ : (r.sbParts d).vx.1.2.crossingKeys.length = (r.sbX d).crossingKeys.length := v₁
  have e₂ : (r.sbParts d).vx.1.2.readoutKeys.length = (r.sbX d).readoutKeys.length := v₂
  unfold Record.slTx
  split
  · rw [closedWith_crossings, closedWith_readouts]
    exact ⟨by omega, by omega⟩
  · rename_i hc
    have hc1 := hcx (by simpa using hc)
    rw [RTree.crossings_sbSubstCorner, RTree.readouts_sbSubstCorner, hc1, one_mul, one_mul]
    exact ⟨by omega, by omega⟩

/-- **The tree of the end `y` before its normal form**: the crossings of the vertex tree and of the trees of the
right side, with one more for each tree of the left side, and their readout leaves. -/
theorem Record.sl_ty_tally (h : SLShape r d)
    (hcy : r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) :
    (r.slTy d).crossingKeys.length ≤ (r.sbY d).crossingKeys.length +
        (((r.sbParts d).J ++ (r.sbParts d).I).filter fun g => !g.1).length +
        stretchSideSum (fun t => t.crossingKeys.length) true ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      (r.slTy d).readoutKeys.length = (r.sbY d).readoutKeys.length +
        stretchSideSum (fun t => t.readoutKeys.length) true ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨v₁, v₂, -⟩ := sbRerootAt_tally r.graph r.sbKeyBound _ _ h.rootY
  obtain ⟨g₁, -, g₃, -⟩ := ygR_tally ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  have hy : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
  rw [← hy] at g₁ g₃
  have e₁ : (r.sbParts d).vy.1.2.crossingKeys.length = (r.sbY d).crossingKeys.length := v₁
  have e₂ : (r.sbParts d).vy.1.2.readoutKeys.length = (r.sbY d).readoutKeys.length := v₂
  unfold Record.slTy
  split
  · rw [closedWith_crossings, closedWith_readouts]
    exact ⟨by omega, by omega⟩
  · rename_i hc
    have hc1 := hcy (by simpa using hc)
    rw [RTree.crossings_sbSubstCorner, RTree.readouts_sbSubstCorner, hc1, one_mul, one_mul]
    exact ⟨by omega, by omega⟩

/-- The closed tree of the leaf before its normal form is the tree of its end. -/
theorem Record.slTu₀_eq (r : Record) (d : ℕ) : r.slTu₀ d = if r.graph.slSide d then r.slTy d else r.slTx d := by
  unfold Record.slTu₀ Record.slTx Record.slTy
  cases hs : r.graph.slSide d
  · have : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; simp [hs]
    simp [this]; rfl
  · have : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; simp [hs]
    simp [this]; rfl

/-- In the final digon, the closed tree of the hub before its normal form is the tree of its end. -/
theorem Record.slTh₀_eq (r : Record) (d : ℕ) (hf : r.graph.slFinal d = true) :
    r.slTh₀ d = if r.graph.slSide d then r.slTx d else r.slTy d := by
  unfold Record.slTh₀ Record.slTx Record.slTy
  have hx : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; simp [hf]
  have hy : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; simp [hf]
  cases hs : r.graph.slSide d
  · simp [hy]; rfl
  · simp [hx]; rfl

/-! ## The trees in normal form -/

/-- The tally of the hanging trees of the bigon and the two vertex trees is at most the tally of all trees. -/
theorem Record.sl_hang_le (h : SLShape r d) (f : RTree → ℕ) :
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
  have e₁ : ((L.set (r.sbParts d).ix 0).set (r.sbParts d).iy 0).sum + f (r.sbY d) =
      (L.set (r.sbParts d).ix 0).sum := by
    have := sum_map_set_add id (L.set (r.sbParts d).ix 0) (r.sbParts d).iy 0 0 (by simpa using hly)
    simp only [List.map_id, id_eq] at this
    rw [list_getD_set_ne _ _ _ h.ix_ne, gy] at this
    omega
  have hsp := Record.stretch_split r d f
  have hrem : (((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).map fun g => f g.2).sum =
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => f g.2).sum := (h.removed.map fun g => f g.2).sum_eq
  rw [Record.trees_sum_split, ← hL]
  omega

theorem Record.sl_vertex_crossings (hn : r.TreesNormal) {i : ℕ} (hi : i < r.vertexTrees.length) :
    (r.vertexTrees.getD i (0, .equality .nil)).2.crossingKeys.length ≤
      2 * (r.vertexTrees.getD i (0, .equality .nil)).2.leaves := by
  have hm : r.vertexTrees.getD i (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  rcases hn.1 _ hm with hN | h0
  · have := hN.crossings_le
    simp only [RTree.crossings] at this
    omega
  · rw [h0]; simp [RTree.crossingKeys, RForest.crossingKeys]

theorem Record.sl_hang_normal (h : SLShape r d) :
    (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.crossingKeys.length).sum +
        ((r.sbParts d).J ++ (r.sbParts d).I).length ≤
      2 * (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.leaves).sum := by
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
  exact key _ h.hangNormal

theorem hang_contours (fs : List (Bool × RTree)) : (fs.map fun f => f.2.contour.length).sum =
    2 * (fs.map fun g => g.2.crossingKeys.length).sum + (fs.map fun g => g.2.readoutKeys.length).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, RTree.contour_length, RTree.ritems_length] at ih ⊢
    omega

/-! ## The budget -/

section Budget

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The budget of the shaded doubled leaf** (Table 14.count): with the trees in normal form and keyed items, the
program grows by at most `75g + 29` nodes and the expressions by at most `228g + 74` nodes, for `g` at least the
tree leaves. -/
theorem shadedLeafOp_budget (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r' : Record} (hop : shadedLeafOpAt ops test scale r d = some r') (h : SLShape r d)
    (hn : r.TreesNormal) (hk : r.ItemsKeyed) (hLR : r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d))
    (hne : d ≠ r.graph.R (r.graph.L d))
    (hcx : r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1)
    (hcy : r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1)
    {g : ℕ} (hg : r.treeLeaves ≤ g) :
    r'.programNodes ≤ r.programNodes + 75 * g + 29 ∧ r'.exprNodes ≤ r.exprNodes + 228 * g + 74 := by
  obtain ⟨⟨more, hm, hml⟩, ⟨new, hnw, hnl⟩⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨p₁, p₂⟩ := Record.sl_program_length r d
  obtain ⟨tx₁, tx₂⟩ := Record.sl_tx_tally h hcx
  obtain ⟨ty₁, ty₂⟩ := Record.sl_ty_tally h hcy
  have hY := Record.slY₀_le r d
  have hU := Record.slSegU_le r d
  have hR := Record.slSegR_le r d
  have hAB := Record.slA_add_slBs_le h hLR hne
  have hit := Record.items_le r hk
  have hie := Record.items_eq_length r
  have hle := Record.treeLeaves_eq' r
  have hcr := Record.treeCrossings_le hn
  have hst : (r.slStubs d).length ≤ (r.slParts d).steps.length := by
    unfold Record.slStubs NormStep.stubs; exact List.length_filterMap_le _ _
  have hu : (r.slTu₀ d).contour.length ≤ 2 * ((r.slTx d).crossingKeys.length + (r.slTy d).crossingKeys.length) +
      (r.slTx d).readoutKeys.length + (r.slTy d).readoutKeys.length := by
    rw [Record.slTu₀_eq]
    split <;> rw [RTree.contour_length, RTree.ritems_length] <;> omega
  have hh : r.graph.slFinal d = true → (r.slTh₀ d).contour.length ≤
      2 * ((r.slTx d).crossingKeys.length + (r.slTy d).crossingKeys.length) +
      (r.slTx d).readoutKeys.length + (r.slTy d).readoutKeys.length := by
    intro hf
    rw [Record.slTh₀_eq r d hf]
    split <;> rw [RTree.contour_length, RTree.ritems_length] <;> omega
  have hhc := Record.sl_hang_normal h
  have hcon := hang_contours ((r.sbParts d).J ++ (r.sbParts d).I)
  have hcI : (stretchContour (r.sbParts d).I).length = ((r.sbParts d).I.map fun f => f.2.contour.length).sum := by
    unfold stretchContour
    simp [List.length_flatMap]
  have hsubI : ((r.sbParts d).I.map fun f => f.2.contour.length).sum ≤
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.contour.length).sum := by
    simp [List.map_append, List.sum_append]
  have hsubL : ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum ≤
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.contour.length).sum := by
    have := sum_filter_add (fun f : Bool × RTree => !f.1) (fun f => f.2.contour.length) ((r.sbParts d).J ++ (r.sbParts d).I)
    omega
  have hCf : (r.slCfine d).length ≤ ((r.sbParts d).I.map fun f => f.2.contour.length).sum +
      ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map fun f => f.2.contour.length).sum := by
    have e₁ : ∀ fs : List (Bool × RTree), (stretchContour fs).length = (fs.map fun f => f.2.contour.length).sum := by
      intro fs; unfold stretchContour; simp [List.length_flatMap]
    unfold Record.slCfine
    have hJ : (r.slParts d).J = (r.sbParts d).J := rfl
    have hI' : (r.slParts d).I = (r.sbParts d).I := rfl
    rw [hJ, hI']
    split <;> simp only [List.length_append, dualList_length, e₁] <;> omega
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((r.sbParts d).J ++ (r.sbParts d).I).length := List.length_filter_le _ _
  have hsC := stretchSideSum_add (fun t => t.crossingKeys.length) ((r.sbParts d).J ++ (r.sbParts d).I)
  have hsR := stretchSideSum_add (fun t => t.readoutKeys.length) ((r.sbParts d).J ++ (r.sbParts d).I)
  have sC := Record.sl_hang_le h fun t => t.crossingKeys.length
  have sR := Record.sl_hang_le h fun t => t.readoutKeys.length
  have sL := Record.sl_hang_le h RTree.leaves
  have vX := Record.sl_vertex_crossings hn h.ix_lt
  have vY := Record.sl_vertex_crossings hn h.iy_lt
  have eX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 = r.sbX d := rfl
  have eY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 = r.sbY d := rfl
  rw [eX] at vX
  rw [eY] at vY
  have hC : r.treeCrossings = (r.trees.map fun t => t.crossingKeys.length).sum := rfl
  have hRd : r.treeReadouts = (r.trees.map fun t => t.readoutKeys.length).sum := rfl
  have hL : r.treeLeaves = (r.trees.map RTree.leaves).sum := rfl
  have ep : r'.programNodes = (r.slProgram d).length + more.length := by
    unfold Record.programNodes; rw [hm, List.length_append]
  have ee : r'.exprNodes = r.exprNodes + new.length := by
    unfold Record.exprNodes; rw [hnw, List.length_append]
  unfold Record.programNodes at ep ⊢
  by_cases hf : r.graph.slFinal d = true
  · have hh' := hh hf
    rw [if_pos hf] at hml hnl
    constructor
    · omega
    · omega
  · rw [if_neg hf] at hml hnl
    constructor
    · omega
    · omega

end Budget

end SymPlGH.Paper.Section14Record
