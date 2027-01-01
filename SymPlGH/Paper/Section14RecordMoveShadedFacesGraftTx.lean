module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftRun
public import SymPlGH.Paper.Section14RecordMoveShadedFacesStubs
public import SymPlGH.Paper.Section14RecordMoveShadedInvEntries
public import SymPlGH.Paper.Section14RecordMoveShadedInvItems

/-!
# The merged entry at `P_x` is a run of the grafted tree of `x` (proof of Lemma 14.23)

A tree without corner leaves has its items as contour (`RTree.citems_of_cornerless`); the graft at `P_x` has none
(`xgR_cornerNames`). So the new entry of `w₁`, re-keyed, is the stretch at its head, then a run of the grafted tree of
`x` before its normal form to its end: the old run before the corner of `P_x`, the graft, and the old run after it
(`sb_x_graft_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem list_inl_of_noRight : ∀ L : List (RItem ⊕ ℕ), (L.filterMap fun x => x.getRight?) = [] →
    L = (L.filterMap Sum.getLeft?).map Sum.inl
  | [], _ => rfl
  | .inl it :: L, h => by
    have h' : (L.filterMap fun x => x.getRight?) = [] := by
      simpa only [List.filterMap_cons, Sum.getRight?_inl] using h
    rw [List.filterMap_cons, Sum.getLeft?_inl]
    simp only [List.map_cons]
    rw [← list_inl_of_noRight L h']
  | .inr c :: L, h => by simp at h

theorem RTree.citems_of_cornerless {t : RTree} (h : t.cornerNames = []) : t.citems = t.ritems.map Sum.inl := by
  rw [RTree.ritems_eq]
  exact list_inl_of_noRight _ (by rw [RTree.citems_corners]; exact h)

mutual
theorem RTree.cornerNames_nil_of_corners : ∀ {t : RTree}, t.corners = 0 → t.cornerNames = []
  | .equality cs, h => RForest.cornerNames_nil_of_corners (cs := cs) h
  | .crossing _ _ _ c, h => RTree.cornerNames_nil_of_corners (t := c) h
  | .readout _ _ _ _, _ => rfl
  | .corner _, h => by simp [RTree.corners] at h

theorem RForest.cornerNames_nil_of_corners : ∀ {cs : RForest}, cs.corners = 0 → cs.cornerNames = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.corners, Nat.add_eq_zero_iff] at h
    simp [RForest.cornerNames, RTree.cornerNames_nil_of_corners h.1, RForest.cornerNames_nil_of_corners h.2]
end

theorem RForest.cornerNames_ofListS : ∀ ts : List RTree,
    (RForest.ofListS ts).cornerNames = ts.flatMap RTree.cornerNames
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.cornerNames, RForest.cornerNames_ofListS ts]

/-- **The graft at `P_x` has no corner leaves**, when the hanging trees have none. -/
theorem xgR_cornerNames (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) (h : ∀ g ∈ fs, g.2.corners = 0) :
    (xgR key p fs).cornerNames = [] := by
  have hl : (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).cornerNames = [] := by
    simp only [RTree.cornerNames, RForest.cornerNames_ofListS, List.flatMap_eq_nil_iff, List.mem_map,
      List.mem_filter]
    rintro t ⟨g, ⟨hg, -⟩, rfl⟩
    exact RTree.cornerNames_nil_of_corners (h g hg)
  unfold xgR
  cases p with
  | none => exact hl
  | some p => exact hl

theorem disjoint_of_flatMap_nodup_graft {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : (f l[i]).Disjoint (f l[j]) := by
  have hp := (List.nodup_flatMap.mp h).2
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact hp i j hi hj h'
  · exact (hp j i hj hi h').symm


/-- The items of a stretch are not re-keyed by the move. -/
theorem sbRR_stretchItems {K : RecordKit} {r : Record} (hI : RunInv K r) (d e' : ℕ) :
    (r.stretchItems e').map (r.sbRR d) = r.stretchItems e' := by
  conv_rhs => rw [← List.map_id (r.stretchItems e')]
  refine List.map_congr_left fun it hit => ?_
  obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
  exact Record.sbRR_of_not_vertex hI d fun t ht hkt =>
    hang_vertex_keys hI ht (r.mem_stretchTrees_lookup _ f hf) it.key (RTree.key_mem_keys_of_ritems _ it hit) hkt

section GraftTx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- The keys of the old trees of `x` and `y` are distinct. -/
theorem sb_xy_keys_disjoint (hI : RunInv K r) {d : ℕ} (hS : SBShape r d) :
    ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys).Disjoint
      ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys) := by
  have h := hI.keysNodup
  unfold Record.rtrees at h
  rw [List.flatMap_append] at h
  have h' := h.sublist (List.sublist_append_left _ _)
  rw [List.flatMap_map] at h'
  have := disjoint_of_flatMap_nodup_graft (f := fun x : ℕ × RTree => x.2.keys) h' hS.ix_lt hS.iy_lt hS.ix_ne
  rw [List.getD_eq_getElem _ _ hS.ix_lt, List.getD_eq_getElem _ _ hS.iy_lt]
  exact this

/-- The path keys of the re-rooted tree of `y` are keys of its old tree. -/
theorem sb_vy_keys {d : ℕ} : ∀ κ ∈ (r.sbParts d).vy.2,
    κ ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := by
  intro κ hκ
  have hdef : (r.sbParts d).vy = sbRerootAt r.graph r.sbKeyBound
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) :=
    rfl
  rw [hdef] at hκ
  unfold sbRerootAt at hκ
  split at hκ
  · simp at hκ
  · exact RTree.sbPathKeys_keys _ _ κ hκ

/-- **The parts of the new entry of `w₁`, re-keyed, is a run of the grafted tree of `x`** before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem sb_x_graft_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ Le Re : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₁' d).map (r.sbRR d) = S₁ ++ (Le ++ (r.sbParts d).xg.ritems ++ Re) ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₁ d).1 ∧ w ≠ r.graph.sbQ d) ∧
      (r.sbParts d).vx.1.2.citems = CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbP d)) :: Re.map Sum.inl ∧
      (r.sbTx₀ d).citems = CA ++ (Le ++ (r.sbParts d).xg.ritems ++ Re).map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S₁, Le, CA, c₁, hhead, ⟨w, hw, hwF, hwQ⟩, hcit, hLE, hkL, hkR⟩ := sb_x_graft hd hu hp spot hI hs dat inv₁ he he₀ hS
  set ρ : RItem → RItem := fun it => it.reroot r.sbKeyBound (r.sbParts d).vx.2 with hρ
  set Re := ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length with hRe
  have hdis := sb_xy_keys_disjoint hI hS
  have hrrX : ∀ it : RItem, it.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys →
      r.sbRR d it = ρ it := by
    intro it hit
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vy.2) fun hm => hdis hit (sb_vy_keys _ hm)]
  have hrrG : ∀ it ∈ (r.sbParts d).xg.ritems, r.sbRR d it = it := by
    intro it hit
    have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
      rfl
    rw [hxg] at hit
    rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact Record.sbRR_of_ge hI d (by rw [h]; omega)
    · exact Record.sbRR_hang hI d hf hk
  have hxgc : (r.sbParts d).xg.citems = (r.sbParts d).xg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (xgR_cornerNames _ _ _ hS.hangFree)
  have hSrr : S₁.map (r.sbRR d) = S₁ := by rw [hw]; exact sbRR_stretchItems hI d _
  refine ⟨S₁, Le.map ρ, Re.map ρ, CA, c₁, ?_, ⟨w, hw, hwF, hwQ⟩, hcit, ?_, hLE⟩
  · show ((r.sbG₁ d).2.1.headD [] ++ (r.sbParts d).xg.ritems ++ Re).map (r.sbRR d) = _
    rw [hhead, List.map_append, List.map_append, List.map_append,
      List.map_congr_left fun it hit => hrrX it (hkL it hit),
      List.map_congr_left hrrG, List.map_id'' (fun _ => rfl),
      List.map_congr_left fun it hit => hrrX it (hkR it hit)]
    rw [hSrr]; simp only [List.append_assoc]
  · have hcnt := hS.cornerP
    rw [← RTree.citems_corners, hcit] at hcnt
    have hCA : Sum.inr (r.graph.sbCname (r.graph.sbP d)) ∉ CA := by
      intro hm
      have : r.graph.sbCname (r.graph.sbP d) ∈ CA.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
        List.count_cons_self] at hcnt
      have := List.count_pos_iff.mpr this
      omega
    show (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems = _
    rw [RTree.citems_sbSubstCorner, hcit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      flatMap_substCitem_of_not_mem _ _ CA hCA, flatMap_substCitem_map_inl, flatMap_substCitem_map_inl]
    simp only [substCitem, ite_true, hxgc, List.map_append, List.append_assoc]

/-- **The new entry of `w₁`, re-keyed, is a run of the grafted tree of `x`**
before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem sb_x_graft_run (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ G : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₁' d).map (r.sbRR d) = S₁ ++ G ∧ (r.sbTx₀ d).citems = CA ++ G.map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S, Le, Re, CA, c₁, h₁, -, -, h₃, h₄⟩ := sb_x_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
  exact ⟨S, _, CA, c₁, h₁, h₃, h₄⟩

end GraftTx

/-- **The graft at `Q_y` has no corner leaves**, when the hanging trees have none. -/
theorem ygR_cornerNames : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ g ∈ fs, g.2.corners = 0) → (ygR fs keys nodes).cornerNames = []
  | [], _, _, _ => rfl
  | f :: fs, keys, nodes, h => by
    have ih := ygR_cornerNames fs keys.tail nodes.tail fun g hg => h g (List.mem_cons_of_mem _ hg)
    have ih' := ygR_cornerNames fs keys nodes fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf := RTree.cornerNames_nil_of_corners (h f List.mem_cons_self)
    unfold ygR
    split
    · simp [RTree.cornerNames, RForest.cornerNames, hf, ih']
    · split
      · simp [RTree.cornerNames, ih]
      · exact ih

section GraftTy

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- The path keys of the re-rooted tree of `x` are keys of its old tree. -/
theorem sb_vx_keys {d : ℕ} : ∀ κ ∈ (r.sbParts d).vx.2,
    κ ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := by
  intro κ hκ
  have hdef : (r.sbParts d).vx = sbRerootAt r.graph r.sbKeyBound
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) :=
    rfl
  rw [hdef] at hκ
  unfold sbRerootAt at hκ
  split at hκ
  · simp at hκ
  · exact RTree.sbPathKeys_keys _ _ κ hκ

/-- **The parts of the new entry of `w₂`, re-keyed, is a run of the grafted tree of `y`** before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem sb_y_graft_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₂ Le Re : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₂' d).map (r.sbRR d) = S₂ ++ (Le ++ (r.sbParts d).yg.ritems ++ Re) ∧
      (∃ w, S₂ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₂ d).1 ∧ w ≠ r.graph.sbP d) ∧
      (r.sbParts d).vy.1.2.citems = CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbQ d)) :: Re.map Sum.inl ∧
      (r.sbTy₀ d).citems = CA ++ (Le ++ (r.sbParts d).yg.ritems ++ Re).map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S₂, Le, CA, c₁, hhead, ⟨w, hw, hwF, hwQ⟩, hcit, hLE, hkL, hkR⟩ := sb_y_graft hd hu hp spot hI hs dat inv₁ he he₀ hS
  set ρ : RItem → RItem := fun it => it.reroot r.sbKeyBound (r.sbParts d).vy.2 with hρ
  set Re := ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length with hRe
  have hdis := sb_xy_keys_disjoint hI hS
  obtain ⟨hxl, -⟩ := Record.sb_pathKeys_lt hI d
  have hrrY : ∀ it : RItem, it.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys →
      r.sbRR d it = ρ it := by
    intro it hit
    unfold Record.sbRR
    refine RItem.reroot_of_not_mem fun hm => ?_
    rcases RItem.reroot_key_cases r.sbKeyBound (r.sbParts d).vy.2 it with h | h
    · rw [h] at hm
      exact hdis (sb_vx_keys _ hm) hit
    · rw [h] at hm
      have := hxl _ hm
      omega
  have hrrG : (r.sbParts d).yg.ritems.map (r.sbRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    refine List.map_congr_left fun it hit => ?_
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact Record.sbRR_of_ge hI d (by omega)
    · exact Record.sbRR_hang hI d hf hk
  have hygc : (r.sbParts d).yg.citems = (r.sbParts d).yg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (ygR_cornerNames _ _ _ hS.hangFree)
  have hSrr : S₂.map (r.sbRR d) = S₂ := by rw [hw]; exact sbRR_stretchItems hI d _
  refine ⟨S₂, Le.map ρ, Re.map ρ, CA, c₁, ?_, ⟨w, hw, hwF, hwQ⟩, hcit, ?_, hLE⟩
  · show ((r.sbG₂ d).2.1.headD [] ++ (r.sbParts d).yg.ritems ++ Re).map (r.sbRR d) = _
    rw [hhead, List.map_append, List.map_append, List.map_append,
      List.map_congr_left fun it hit => hrrY it (hkL it hit), hrrG,
      List.map_congr_left fun it hit => hrrY it (hkR it hit)]
    rw [hSrr]; simp only [List.append_assoc]
  · have hcnt := hS.cornerQ
    rw [← RTree.citems_corners, hcit] at hcnt
    have hCA : Sum.inr (r.graph.sbCname (r.graph.sbQ d)) ∉ CA := by
      intro hm
      have : r.graph.sbCname (r.graph.sbQ d) ∈ CA.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
        List.count_cons_self] at hcnt
      have := List.count_pos_iff.mpr this
      omega
    show (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems = _
    rw [RTree.citems_sbSubstCorner, hcit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      flatMap_substCitem_of_not_mem _ _ CA hCA, flatMap_substCitem_map_inl, flatMap_substCitem_map_inl]
    simp only [substCitem, ite_true, hygc, List.map_append, List.append_assoc]

/-- **The new entry of `w₂`, re-keyed, is a run of the grafted tree of `y`**
before its normal form: after the
stretch at its head, the run from a corner (or the start) to the end of the contour. -/
theorem sb_y_graft_run (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₂ G : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbE₂' d).map (r.sbRR d) = S₂ ++ G ∧ (r.sbTy₀ d).citems = CA ++ G.map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨S, Le, Re, CA, c₁, h₁, -, -, h₃, h₄⟩ := sb_y_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
  exact ⟨S, _, CA, c₁, h₁, h₃, h₄⟩

end GraftTy

end SymPlGH.Paper.Section14Record