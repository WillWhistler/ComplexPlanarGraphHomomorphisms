module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreCover

/-!
# The runs of the shaded doubled leaf: what the steps of the normal form of the hub keep at the record after the merge
(Lemma 14.40)

At the record after the merge (`Record.slPostMerge`) the state of the trees has distinct keys below the first fresh
key of the normal form of the hub, nodes below its program, and the items of the faces have keys below that key; with
the nodes of the normal form of the hub occurring nowhere, the invariants of the steps hold
(`Record.slPost_stepInvB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {d : ℕ} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))

include hI h hcnt in
/-- The first fresh key of the normal form of the hub is at least the first fresh key of the move. -/
theorem slHubS_ge : (r.sbS₀ d).2 ≤ (r.slHubS d).2 := by
  obtain ⟨hnd, hlt⟩ := slPre_keys hI h hcnt
  unfold slHubS
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    have hix := slTreesWith_ix_lt h (r.slTx d) (r.slTy d)
    obtain ⟨-, -, hb⟩ := (norm_runD_at (r.slPreTrees d) (r.sbParts d).ix hix (r.sbS₀ d) hnd hlt).2
    have hgx : (r.slPreTrees d)[(r.sbParts d).ix] = r.slTx d := slTreesWith_getElem_x h _ _ hix
    rw [hgx] at hb
    have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
    rw [hnx]; exact hb
  · exact le_refl _

/-- The program at the start of the normal form of the hub extends the program with the strings of the move, and the
program of the normal forms extends it. -/
theorem slHubS_prog (r : Record) (d : ℕ) : (∃ m, (r.slHubS d).1 = (r.sbParts d).sLL.2 ++ m) ∧
    ∃ m, r.slProgram d = (r.slHubS d).1 ++ m := by
  have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
  obtain ⟨a, ha⟩ := RTree.norm_grow (r.slTx d) (r.sbS₀ d)
  obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
  have hp : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 := rfl
  unfold slHubS
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨⟨a, by rw [hnx]; exact ha⟩, b, by rw [hp, hb]⟩
  · simp only [ite_true]
    refine ⟨⟨[], by simp [Record.sbS₀]⟩, a ++ b, ?_⟩
    rw [hp, hb, hnx, ha]; simp [Record.sbS₀]

include h in
/-- **The items of the record, re-keyed, have keys below the first fresh key of the move.** -/
theorem slRR_key_lt_S₀ {it₀ : RItem} (hmem : it₀ ∈ r.allItems) : (r.slRR d it₀).key < (r.sbS₀ d).2 := by
  have hk := item_lt_sbKeyBound hmem
  have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
    intro x hx
    have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxX
  have key1 : ∀ (b : ℕ) (ks : List ℕ) (it : RItem), (it.reroot b ks).key = it.key ∨
      ((it.reroot b ks).key = b + it.key ∧ it.key ∈ ks) := by
    intro b ks it
    unfold RItem.reroot
    rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs with hh <;> simp [hh]
  show (r.slRR d it₀).key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length
  unfold slRR
  rcases key1 r.sbKeyBound (r.slParts d).vy.2 it₀ with e₁ | ⟨e₁, -⟩ <;>
    rcases key1 r.sbKeyBound (r.slParts d).vx.2 (it₀.reroot r.sbKeyBound (r.slParts d).vy.2) with
      e₂ | ⟨e₂, hm⟩
  · rw [e₂, e₁]; omega
  · rw [e₂, e₁]; have := hbx _ (e₁ ▸ hm); omega
  · rw [e₂, e₁]; omega
  · rw [e₁] at hm; have := hbx _ hm; omega

include h in
/-- **A re-keyed item with a key below the first fresh key keeps its key below it.** -/
theorem slRR_key_lt_of (it : RItem) (hk : it.key < (r.sbS₀ d).2) : (r.slRR d it).key < (r.sbS₀ d).2 := by
  have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
    intro x hx
    have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxX
  have hby : ∀ x ∈ (r.sbParts d).vy.2, x < r.sbKeyBound := by
    intro x hx
    have hxY := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootY x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.iy_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxY
  have key1 : ∀ (b : ℕ) (ks : List ℕ) (it : RItem), (it.reroot b ks).key = it.key ∨
      ((it.reroot b ks).key = b + it.key ∧ it.key ∈ ks) := by
    intro b ks it
    unfold RItem.reroot
    rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs with hh <;> simp [hh]
  have hS : (r.sbS₀ d).2 = 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := rfl
  rw [hS] at hk ⊢
  unfold slRR
  rcases key1 r.sbKeyBound (r.slParts d).vy.2 it with e₁ | ⟨e₁, hm₁⟩ <;>
    rcases key1 r.sbKeyBound (r.slParts d).vx.2 (it.reroot r.sbKeyBound (r.slParts d).vy.2) with e₂ | ⟨e₂, hm⟩
  · rw [e₂, e₁]; exact hk
  · rw [e₂, e₁]; have := hbx _ (e₁ ▸ hm); omega
  · rw [e₂, e₁]; have := hby _ hm₁; omega
  · rw [e₁] at hm; have := hbx _ hm; omega

include hI h in
/-- **The items of the graft at the hub have keys below the first fresh key.** -/
theorem slGh_key_lt : ∀ it ∈ (r.slGh d).ritems, it.key < (r.sbS₀ d).2 := by
  intro it hit
  have hk := RTree.ritems_keys _ it hit
  obtain ⟨-, holt⟩ := Record.sl_old_parts hI h
  have hS : (r.sbS₀ d).2 = 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := rfl
  rw [hS]
  unfold slGh at hk
  split at hk
  · have hs := (xgR_keys_subperm (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).subset
      (show it.key ∈ (r.slParts d).xg.keys from hk)
    rcases List.mem_cons.mp hs with e | hl
    · omega
    · have := holt it.key (by simp only [List.mem_append]; tauto); omega
  · have hs := (ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
      (by simp)).subset (show it.key ∈ (r.slParts d).yg.keys from hk)
    rcases List.mem_append.mp hs with hl | hl
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp hl
      rw [List.mem_range] at hi; omega
    · have := holt it.key (by simp only [List.mem_append]; tauto); omega

include hI h in
/-- **The merged reading has keys below the first fresh key.** -/
theorem slReading₀_keys (hFS : SLFaceShape r d) : ∀ it ∈ r.slReading₀ d, it.key < (r.sbS₀ d).2 := by
  have hW : ∀ e ∈ r.slEn d, ∀ x ∈ e, x ∈ r.allItems := by
    intro e he x hx
    refine List.mem_flatMap.mpr ⟨r.slW d, hFS.W_mem, ?_⟩
    unfold Record.slEn endAt at he
    exact List.mem_flatten.mpr ⟨e, List.mem_rotate.mp he, hx⟩
  intro it hit
  unfold slReading₀ Record.faceReading slMents₀ at hit
  obtain ⟨l, hl, hx₀⟩ := List.mem_flatten.mp hit
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hx₀
  subst hxe
  clear hx₀ hl hit
  rcases List.mem_cons.mp he with rfl | he
  · unfold slE₁ at hx
    rcases List.mem_append.mp hx with hx₁ | hseg
    · rcases List.mem_append.mp hx₁ with hhead | hgh
      · cases hen : r.slEn d with
        | nil => rw [hen] at hhead; simp at hhead
        | cons a l' =>
          rw [hen] at hhead
          exact slRR_key_lt_S₀ h (hW a (by rw [hen]; exact List.mem_cons_self) x hhead)
      · exact slRR_key_lt_of h x (slGh_key_lt hI h x hgh)
    · have hx' := List.mem_of_mem_drop (show x ∈ ((r.slEn d).getD ((r.slEn d).length - 2) []).drop
        (r.slBs d).length from hseg)
      have hm : (r.slEn d).getD ((r.slEn d).length - 2) [] ∈ r.slEn d ∨
          (r.slEn d).getD ((r.slEn d).length - 2) [] = [] := by
        rw [List.getD_eq_getElem?_getD]
        cases hg : (r.slEn d)[(r.slEn d).length - 2]? with
        | none => right; rfl
        | some v => left; exact List.mem_of_getElem? hg
      rcases hm with hm | hm
      · exact slRR_key_lt_S₀ h (hW _ hm x hx')
      · rw [hm] at hx'; simp at hx'
  · exact slRR_key_lt_S₀ h (hW e (List.mem_of_mem_drop (List.mem_of_mem_dropLast (List.mem_of_mem_dropLast he))) x hx)

end Record

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The invariants of the steps hold at the record after the merge**, when the nodes of the normal form of the hub
occur nowhere and the merged reading has keys below the first fresh key of the move. -/
theorem Record.slPost_stepInvB (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r : Record} {d N : ℕ}
    (hI : RunInv K r) (h : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hRB : Backward (r.slCl ops scale d N).1.program) {B : ℕ}
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N)
      (r.slHubS d).1.length B)
    (hread : ∀ it ∈ r.slReading₀ d, it.key < (r.sbS₀ d).2) :
    Record.StepInvB Cat K (r.slPostX d ops scale N)
      ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)) (r.slPostFaces d ops scale N) B := by
  obtain ⟨hnd, hlt⟩ := Record.slPostTrees_keys hI h hcnt
  have hge := Record.slHubS_ge hI h hcnt
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := Record.slHubS_prog r d
  obtain ⟨m₃, hm₃⟩ := slCl_prog ops scale r d N
  have hsub := Record.slPostTrees_sublist h
  have hb := Record.slPre_below hI d
  have hbelow : ∀ t ∈ r.slPostTrees d, t.NodesBelow (r.slHubS d).1.length := fun t ht =>
    RTree.nodesBelow_mono (by rw [hm₁, List.length_append]; omega) t (hb t (hsub.subset ht))
  set σ := treesState (r.slPostTrees d) (r.slHubS d) with hσ
  have hc : ∀ c ∈ σ.cross, c.1 < σ.b ∧ c.2.1 < σ.ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    refine ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩), ?_⟩
    exact RTree.crossKN_below t (hbelow t ht) (c.1, c.2.1) (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)
  have hr : ∀ c ∈ σ.reads, c.1 < σ.b ∧ c.2.1 < σ.ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    exact ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.readouts_keys t c hct⟩), RTree.readKND_below t (hbelow t ht) c hct⟩
  have hkeys : (σ.cross.map Prod.fst ++ σ.reads.map Prod.fst).Nodup :=
    (keys_perm_flat (r.slPostTrees d)).nodup_iff.mp hnd
  exact
    { pre := ⟨m₂ ++ m₃, by show (r.slCl ops scale d N).1.program = _; rw [hm₃, hm₂, List.append_assoc]; rfl⟩
      backward := hRB
      keysNd := hkeys.sublist ((List.filter_sublist).map _ |>.append (List.Sublist.refl _))
      crossLt := fun c hcm => hc c (List.mem_filter.mp hcm).1
      readLt := hr
      itemsLt := by
        intro f hf its hits it hit
        show it.key < (r.slHubS d).2
        refine lt_of_lt_of_le ?_ hge
        unfold Record.slPostFaces at hf
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hf
        split at hits
        · simp only [renumberFace, List.mem_singleton] at hits
          subst hits
          rw [stubsFilter_eq] at hit
          exact hread it (List.mem_filter.mp hit).1
        · simp only [renumberFace] at hits
          obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
          obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
          have hfm : r.faces[i] ∈ r.faces := List.getElem_mem hi
          exact Record.slRR_key_lt_S₀ h (List.mem_flatMap.mpr ⟨r.faces[i], hfm,
            List.mem_flatten.mpr ⟨its₀, by simpa using hits₀, hit₀⟩⟩)
      absentNew := hab _ (fun c hcm => (hc c (List.mem_filter.mp hcm).1).2) (fun c hcm => (hr c hcm).2)
        (le_refl _) }

end Inv

end SymPlGH.Paper.Section14Record
