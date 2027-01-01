module

public import SymPlGH.Paper.Section14RecordMoveM2MergedMatch
public import SymPlGH.Paper.Section14RecordMoveM2DenotesWord
public import SymPlGH.Paper.Section14RecordMoveM2InvRunEntries
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeys
public import SymPlGH.Paper.Section14RecordMoveShadedTreesClean
public import SymPlGH.Paper.Section14RecordMoveM2RotAgree

/-!
# The merged tree after the contraction matches the merged record (Lemma 14.8)

After the contraction at `d`, the merged root tree of the state (the strip through the interval word above the tree of
the first neighbour, beside the tree of the second; its marks made trivial) matches the normal form of the merged
tree of the record (`M2Run.merged_matches`): the two re-rooted trees of the neighbours are merged with the cleaned
re-rooted state trees, the keys of the first neighbour keep their names (they are no keys of the moved interval), the
interval word is the string of the pieces and the old legs of the interval are its legs on the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-! ## Generic facts -/

/-- The interval word has one letter for each leg when each tree reads its legs. -/
theorem intervalWord_length_of {fs : List (Bool × CTree)} {ltr : ℕ → Letter}
    (h : ∀ f ∈ fs, f.2.word (Kt.strand f.1) = f.2.legs.map ltr) :
    (intervalWord Kt fs).length = (intervalLegs fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [intervalWord, intervalLegs, List.flatMap_cons, List.length_append] at ih ⊢
    rw [h f List.mem_cons_self, List.length_map, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- A cleaned tree re-rooted at one of its leaves under a leaf has no empty strip. -/
theorem CTree.stripsFull_clean_rerootIn (t : CTree) {k : ℕ} (hk : k ∈ t.leaves) (c : ℕ) :
    CTree.StripsFull (t.clean.rerootIn k (.leaf c)) := by
  have hne : t.clean.isEmptyCopy = false := by
    cases h : t.clean.isEmptyCopy
    · rfl
    · rw [CTree.leaves_eq_nil_of_isEmptyCopy h] at hk; simp at hk
  refine CTree.stripsFull_of_isClean _ (CTree.isClean_rerootIn k _ _ (CTree.isClean_clean t hne) trivial rfl ?_)
  rw [CTree.leaves_clean]; exact hk

/-- The vertex tree re-rooted at a dart is in normal form, when the corner of the dart is a corner leaf of the tree
unless it is its root. -/
theorem rerootAt_normal {r : Record} {B j : ℕ} (hn : (r.treeAt j).2.Normal)
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt B j).Normal := by
  unfold Record.rerootAt
  split
  · exact hn
  · exact RTree.normal_rerootIn_corner _ _ _ _ hn (hk ‹_›)

/-- The keys of the moved interval lie below the key bound. -/
theorem m2IK_lt {r : Record} {d κ : ℕ} (h : κ ∈ r.m2IK d) : κ < r.keyBound := by
  unfold Record.m2IK intervalKeys Record.m2Interval at h
  split_ifs at h <;>
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.mem_append, List.mem_flatMap] at h
  · rcases h with ⟨g, hg, hk⟩ | ⟨g, hg, hk⟩
    · exact lt_keyBound_of_tree r (List.mem_append_right _ (stretchOf_mem _ hg)) hk
    · exact lt_keyBound_of_tree r (List.mem_append_right _ (stretchOf_mem _ hg)) hk
  · rcases h with (⟨g, hg, hk⟩ | hk) | ⟨g, hg, hk⟩
    · exact lt_keyBound_of_tree r (List.mem_append_right _ (stretchOf_mem _ hg)) hk
    · exact treeAt_keys_lt hk
    · exact lt_keyBound_of_tree r (List.mem_append_right _ (stretchOf_mem _ hg)) hk

/-- The keys of the moved interval are no keys of the tree at a dart of another vertex tree. -/
theorem m2IK_apart {r : Record} {d : ℕ} (hI : RunInvCore K r) {j : ℕ} (hne : r.treeAt j ≠ r.treeAt (r.m2z d)) {κ : ℕ}
    (h₁ : κ ∈ (r.treeAt j).2.keys) (h₂ : κ ∈ r.m2IK d) : False := by
  unfold Record.m2IK intervalKeys Record.m2Interval at h₂
  split_ifs at h₂ <;>
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.mem_append, List.mem_flatMap] at h₂
  · rcases h₂ with ⟨g, hg, hk⟩ | ⟨g, hg, hk⟩
    · exact keys_treeAt_stretch hI j (stretchOf_mem _ hg) h₁ hk
    · exact keys_treeAt_stretch hI j (stretchOf_mem _ hg) h₁ hk
  · rcases h₂ with (⟨g, hg, hk⟩ | hk) | ⟨g, hg, hk⟩
    · exact keys_treeAt_stretch hI j (stretchOf_mem _ hg) h₁ hk
    · exact keys_treeAt_apart hI hne h₁ hk
    · exact keys_treeAt_stretch hI j (stretchOf_mem _ hg) h₁ hk

/-- **A re-rooted neighbour tree under the naming after the contraction** reads as under the re-rooting naming, on
the program before the pieces. -/
theorem m2_toCTree_neighbour {r : Record} {nm : Naming} {d : ℕ} (hI : RunInvCore K r)
    {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true)
    (hne : r.treeAt j ≠ r.treeAt (r.m2z d)) (yf ys : List ℕ) :
    (r.rerootAt r.keyBound j).toCTree (r.m2Wy d).1
        (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys) =
      (r.rerootAt r.keyBound j).toCTree r.program (rerootNaming nm r.keyBound) := by
  obtain ⟨⟨more, hmore⟩, -, -⟩ := m2Wy_facts (d := d) hI
  have tx := treeAt_trees hj
  obtain ⟨hb, -, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound j (hI.treesBelow _ tx) (hI.fit _ tx)
  rw [hmore]
  refine RTree.toCTree_append r.program more hI.backward _ _ _ hb fun κ hκ s i => ?_
  have h2 : κ < 2 * r.keyBound := rerootAt_keys hj κ hκ
  refine m2BaseNaming_other nm r.keyBound _ _ yf ys (by omega) (fun hIK => ?_) s i
  rcases (rerootAt_keys_facts hI j).2 κ hκ with ⟨h₁, -⟩ | ⟨κ', -, rfl⟩
  · exact m2IK_apart hI hne h₁ hIK
  · have := m2IK_lt hIK; omega

/-- The record of a lift has the darts of a record of the state. -/
theorem liftAt_vert {st : OState Dt} {c : Dt} {v : VRec Dt} (hv : v ∈ (st.liftAt c).verts) :
    ∃ u ∈ st.verts, v.root = u.root ∧ v.ds = u.ds := by
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
  exact ⟨u, hu', by split_ifs <;> rfl, by split_ifs <;> rfl⟩

/-- **The merged tree before its normal form is merged with the shape of the state**: with a string, the strip through
it above the tree of `x` beside that of `x'`; without, the two trees side by side. -/
theorem m2Mg_merged {r : Record} {d : ℕ} (nm : Naming) {Zx Zx' : CTree}
    (hX : CTree.Merged ((r.m2Tx d).toCTree (r.m2Wy d).1 nm) Zx)
    (hX' : CTree.Merged ((r.m2Tx' d).toCTree (r.m2Wy d).1 nm) Zx') {a b : List ℕ}
    (ha : names nm (2 * r.keyBound) nearSide 0 ((r.m2Wy d).1.word (r.m2Wy d).2).length = a)
    (hb : names nm (2 * r.keyBound) farSide 0 ((r.m2Wy d).1.word (r.m2Wy d).2).length = b) :
    CTree.Merged ((r.m2Mg d).toCTree (r.m2Wy d).1 nm)
      (if intervalPieces (r.m2Fz d) = [] then .copy (.cons Zx (.cons Zx' .nil))
       else .copy (.cons (.strip ((r.m2Wy d).1.word (r.m2Wy d).2) a b Zx) (.cons Zx' .nil))) := by
  unfold Record.m2Mg m2Merge
  split_ifs with hp
  · simp only [RTree.toCTree, RForest.toCForest]
    exact .copy _ _ (.cons _ _ _ _ hX (.cons _ _ _ _ hX' .nil))
  · exact m2Raw_merged _ nm _ _ hX hX' ha hb

/-! ## The merged tree -/

variable {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The merged root tree after the contraction, its dead strips cleared, matches the normal form of the merged tree
of the record**, under the naming after the contraction, from the word and the legs of the interval read on the
state. -/
theorem M2Run.merged_matches (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (hW : intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) =
      piecesWord r₁.program (intervalPieces (r₁.m2Fz d)))
    (hy : intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = r₁.m2OldLegs nm d) (s : Bool) :
    CTree.Matches Kt s (CTree.clearDead (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks)
      ((r₁.m2Nf d).1.toCTree (r₁.m2Nf d).2.1.1 (r₁.m2Naming nm d R.yf R.ys)) := by
  -- the interval of the state: its word and its legs
  obtain ⟨u, hu', hxu, he⟩ := m2PZ_liftAt hu R.pieces R.spot R.move R.away R.black
  have hF : ((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀ =
      st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, u.tree)] ++ st.fringes (st.S.left R.x₀) := by
    unfold OState.m2Fz
    rw [he]
    rfl
  have hroot := (R.z_record hu hu' hxu).1
  have hlen : (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length =
      (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length := by
    rw [hF]
    refine intervalWord_length_of (ltr := st.ltr) fun f hf => ?_
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (hf | rfl) | hf
    · exact (hu.fringe_ok _ f hf).2.2.1
    · have := (hu.tree_ok u hu').2.1
      rw [hroot] at this
      exact this
    · exact (hu.fringe_ok _ f hf).2.2.1
  have hlys : R.ys.length = (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length := by
    have := congrArg List.length R.fresh.letters_s
    simp only [List.length_map] at this
    exact this
  -- the two neighbours
  obtain ⟨hthree₀, -, -, -⟩ := R.vertexTrees_three hu
  obtain ⟨more₀, hm₀⟩ := hA.program
  have hbelow : ∀ j, (∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) →
      (r.rerootAt r.keyBound j).toCTree r₁.program (rerootNaming nm r.keyBound) =
        (r.rerootAt r.keyBound j).toCTree r.program (rerootNaming nm r.keyBound) := fun j hj => by
    obtain ⟨hb, -, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound j (hI.treesBelow _ (treeAt_trees hj))
      (hI.fit _ (treeAt_trees hj))
    rw [hm₀]
    exact RTree.toCTree_append r.program more₀ hI.backward _ _ _ hb fun _ _ _ _ => rfl
  obtain ⟨hthree, hza, hzc, hac⟩ := R.vertexTrees_three hu
  simp only [← hA.vertexTrees, ← hA.atVertex, ← hA.treeAt, ← hA.m2z d, ← hA.graph] at hthree hza hzc hac
  have hx : ∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.m2Ra d) = true := hthree (r₁.graph.m2ra (r₁.m2z d)) (by simp)
  have hx' := hthree (r₁.graph.R (r₁.graph.L (r₁.m2z d))) (by simp)
  obtain ⟨a₁, a₂, a₃⟩ := m2Merge_facts (d := d) hI₁ hx hx'
  obtain ⟨-, hB, hlt⟩ := m2Wy_facts (d := d) hI₁
  have hya : st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
    unfold OState.black
    have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [hli, st.C.colourAcrossEdge]
    have hb := R.black
    unfold OState.black at hb
    rw [st.C.colour_at_next_vertex] at hb
    simpa using hb
  have hyc : st.black (st.S.right (st.S.left R.x₀)) = true := by
    unfold OState.black
    have hc := st.C.colourAtFace (st.S.left R.x₀)
    rw [Equiv.Perm.mul_apply] at hc
    rw [hc]
    exact R.black
  have hea : r₁.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    rw [hA.m2Ra]
    unfold Record.m2Ra
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have hec : r₁.graph.R (r₁.graph.L (r₁.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [hA.m2z, hA.graph, ← R.hx, enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL]
  obtain ⟨ua, hua, hyua, hMa⟩ := M2Run.rerootAt_merged hu R hya
  obtain ⟨uc, huc, hyuc, hMc⟩ := M2Run.rerootAt_merged hu R hyc
  have inv := (OState.openInv_liftAt hu R.pieces R.spot).inv
  have mv := R.spot.m2At hu R.move R.away
  obtain ⟨va, hva, hrva, hXa⟩ := OState.m2X_spec inv mv R.black
  obtain ⟨vc, hvc, hrvc, hXc⟩ := OState.m2X'_spec inv mv R.black
  have hyva : st.S.left⁻¹ (st.S.right R.x₀) ∈ va.root :: va.ds := by
    obtain ⟨u₀, hu₀, hr₀, hd₀⟩ := liftAt_vert hva
    rw [hr₀, hd₀] at hrva ⊢
    have cyc : IsCycleList st.S.left⁻¹ (u₀.root :: u₀.ds) :=
      hu.records.vertCycle (u₀.root, u₀.ds) (List.mem_map.mpr ⟨u₀, hu₀, rfl⟩)
    have h₁ : st.S.left.SameCycle u₀.root (st.S.right R.x₀) :=
      Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hrva)
    have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
    exact uinv_mem_vert_of_sameCycle hu hu₀ (h₁.trans hraL.symm)
  obtain ⟨ua', hua', hyua', hCa⟩ := lift_reroot_clean hu R.spot.white hva hyva hya
  obtain ⟨uc', huc', hyuc', hCc⟩ := lift_reroot_clean hu R.spot.white hvc hrvc hyc
  have e₁ := uinv_vert_unique hu hua hua' hyua hyua'
  have e₂ := uinv_vert_unique hu huc huc' hyuc hyuc'
  subst e₁ e₂
  set nmB := m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys
  set Zx := if ua.root = st.S.left⁻¹ (st.S.right R.x₀) then ua.tree.clean else
    ua.tree.clean.rerootIn (st.cname (st.S.left⁻¹ (st.S.right R.x₀))) (.leaf (st.cname ua.root))
  set Zx' := if uc.root = st.S.right (st.S.left R.x₀) then uc.tree.clean else
    uc.tree.clean.rerootIn (st.cname (st.S.right (st.S.left R.x₀))) (.leaf (st.cname uc.root))
  have hXa' : CTree.Merged ((r₁.m2Tx d).toCTree (r₁.m2Wy d).1 nmB) Zx := by
    unfold Record.m2Tx
    rw [m2_toCTree_neighbour hI₁ hx (fun h => hza h.symm) R.yf R.ys, hea, hA.keyBound, hA.rerootAt,
      hbelow _ (by rw [← hea, hA.m2Ra]; exact hthree₀ _ (by simp [Record.m2Ra]))]
    exact hMa
  have hXc' : CTree.Merged ((r₁.m2Tx' d).toCTree (r₁.m2Wy d).1 nmB) Zx' := by
    unfold Record.m2Tx'
    rw [m2_toCTree_neighbour hI₁ hx' (fun h => hzc h.symm) R.yf R.ys, hec, hA.keyBound, hA.rerootAt,
      hbelow _ (by rw [← hec, hA.m2z, hA.graph]; exact hthree₀ _ (by simp))]
    exact hMc
  have hfull : ∀ (w : VRec Dt), w ∈ st.verts → ∀ y, y ∈ w.root :: w.ds → st.black y = true →
      CTree.StripsFull (if w.root = y then w.tree.clean else
        w.tree.clean.rerootIn (st.cname y) (.leaf (st.cname w.root))) := by
    intro w hw y hyw hby
    split_ifs with hr
    · exact CTree.stripsFull_clean_norm _
    · have hyd : y ∈ w.ds := by
        rcases List.mem_cons.mp hyw with h | h
        · exact absurd h.symm hr
        · exact h
      refine CTree.stripsFull_clean_rerootIn _ ?_ _
      rw [CTree.leaves_eq_items, hu.items w hw]
      exact List.mem_filterMap.mpr ⟨Sum.inr (st.cname y), List.mem_flatten.mpr
        ⟨_, List.mem_map_of_mem hyd, by simp [OState.cornerItems, hby]⟩, rfl⟩
  have hF₁ := hfull ua hua _ hyua hya
  have hF₂ := hfull uc huc _ hyuc hyc
  -- the parts of the state tree
  have hA : ((st.liftAt R.c).m2X R.x₀).tree.stripMarks.clean = Zx.clean := by rw [hXa]; exact hCa
  have hB' : ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks.clean = Zx'.clean := by rw [hXc]; exact hCc
  have hT : ((((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks) =
      .copy (.cons (.strip (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
        (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) ((st.liftAt R.c).m2X R.x₀).tree.stripMarks)
        (.cons ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks .nil)) := rfl
  -- the merged tree of the record and the shape of the state
  have hsB : Backward ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1).1 := hB
  by_cases hp : intervalPieces (r₁.m2Fz d) = []
  · have hM := m2Mg_merged (r := r₁) (d := d) nmB hXa' hXc' rfl rfl
    rw [if_pos hp] at hM
    have hN := RTree.norm_merged Kt (r₁.m2Mg d) ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1) hsB a₁ a₂ a₃ nmB _ hM
      ⟨hF₁, hF₂, trivial⟩
    have hIW : intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = [] := by rw [hW, hp]; rfl
    have hys : R.ys = [] := List.length_eq_zero_iff.mp (by rw [hlys, hIW]; rfl)
    have hIL : intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = [] :=
      List.length_eq_zero_iff.mp (by rw [← hlen, hIW]; rfl)
    refine matches_of_merged ?_
    rw [CTree.clean_clearDead_congr (U := .copy (.cons Zx (.cons Zx' .nil))) ?_]
    · exact hN
    · rw [hT, hIW, hIL, hys]
      simp only [List.reverse_nil, CTree.clean_copy, CForest.clean_cons, CTree.clean_strip_nil, hA, hB']
  · have hWd : (r₁.m2Wy d).1.word (r₁.m2Wy d).2 = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) := by
      unfold Record.m2Wy m2Write
      rw [if_neg hp]
      exact (writePieces_spec hI₁.backward _ hp (m2Pieces_below hI₁)).2.2.2.1
    have hl₁ : R.ys.length = ((r₁.m2Wy d).1.word (r₁.m2Wy d).2).length := by rw [hlys, hW, hWd]
    have hl₂ : (r₁.m2OldLegs nm d).length = ((r₁.m2Wy d).1.word (r₁.m2Wy d).2).length := by
      rw [← hy, ← hlen, hW, hWd]
    have hM := m2Mg_merged (r := r₁) (d := d) nmB hXa' hXc' (a := R.ys.reverse) (b := r₁.m2OldLegs nm d)
      (by rw [← hl₁]; exact names_m2BaseNaming_near _ _ _ _ _ _)
      (by rw [← hl₂]; exact names_m2BaseNaming_far _ _ _ _ _ _)
    rw [if_neg hp] at hM
    have hWne : (r₁.m2Wy d).1.word (r₁.m2Wy d).2 ≠ [] := by
      obtain ⟨more, hm, hN⟩ := writePieces_noEmpty r₁.program (intervalPieces (r₁.m2Fz d)) hp
      have hN' : NoEmpty (r₁.m2Wy d).1 := by
        unfold Record.m2Wy m2Write
        rw [if_neg hp, hm]
        exact (noEmpty_of_words_nonempty hI₁.wordsNonempty).append hN
      exact words_nonempty_of_noEmpty hB hN' _ (hlt hp)
    have hN := RTree.norm_merged Kt (r₁.m2Mg d) ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1) hsB a₁ a₂ a₃ nmB _ hM
      ⟨⟨fun h => hWne h.1, hF₁⟩, hF₂, trivial⟩
    refine matches_of_merged ?_
    rw [CTree.clean_clearDead_congr (U := .copy (.cons (.strip ((r₁.m2Wy d).1.word (r₁.m2Wy d).2) R.ys.reverse
      (r₁.m2OldLegs nm d) Zx) (.cons Zx' .nil))) ?_]
    · exact hN
    · rw [hT, hW, ← hWd, hy]
      exact clean_m2shape _ _ _ hA hB'

end SymPlGH.Paper.Section14Record
