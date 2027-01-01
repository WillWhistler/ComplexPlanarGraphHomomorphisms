module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvItems
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubCount

/-!
# The shaded doubled leaf on records: the items are keyed after the move (Lemma 14.9(b), proof of Lemma 14.23)

Every item of a reading after the shaded doubled leaf is an item of a tree (`shadedLeafOp_itemsOfTrees`): an item
before the steps is an item of a tree that the move keeps, of the old tree of the hub or of the graft of the hub; it
is not an item of the tree of the leaf nor of a hanging tree of the leaf's side, since those are read in the removed
entries of `R d` and `L d` and the items are keyed (`Record.sl_S_excl`). The items before the steps are distinct by
key and side (`Record.sl_pre_nodup`), stay so re-keyed, and the steps write fresh keys; so the items after the move
are keyed (`shadedLeafOp_itemsKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem mem_flatten_mapIdx_gen_sl {α β : Type} (q : ℕ → α → List β) (l : List α) {x : β}
    (hx : x ∈ (l.mapIdx q).flatten) : ∃ (i : ℕ) (hi : i < l.length), x ∈ q i l[i] := by
  obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_mapIdx_sl q l hL
  exact ⟨i, hi, hxL⟩

namespace Record

variable {r : Record} {d : ℕ}

/-- The items before the steps are old items or items of the graft of the hub. -/
theorem sl_S_src : ∀ it ∈ r.slS d, it ∈ r.allItems ∨ it ∈ (r.slGh d).ritems := by
  intro it hit
  obtain ⟨i, hi, hx⟩ := mem_flatten_mapIdx_gen_sl (r.slP d) r.faces hit
  have hmem : r.faces[i] ∈ r.faces := List.getElem_mem hi
  have G : ∀ e ∈ r.faces[i].2.1, ∀ x ∈ e, x ∈ r.allItems := fun e he x hx =>
    List.mem_flatMap.mpr ⟨_, hmem, List.mem_flatten.mpr ⟨e, he, hx⟩⟩
  unfold Record.slP at hx
  split at hx
  · rename_i hiW
    subst hiW
    have hW : r.faces[Section14Record.faceOf r (r.graph.L d)] = r.slW d := by
      unfold Record.slW; rw [List.getD_eq_getElem _ _ hi]
    rw [hW] at G
    have GE : ∀ e ∈ r.slEn d, ∀ x ∈ e, x ∈ r.allItems := fun e he x hx => G e (List.mem_rotate.mp he) x hx
    simp only [Record.slB, List.flatten_cons, List.mem_append, Record.slE₁] at hx
    rcases hx with ((h₁ | h₁) | h₁) | h₁
    · obtain ⟨e, he, hx⟩ := headD_mem_sub h₁
      exact Or.inl (GE e he it hx)
    · exact Or.inr h₁
    · have h₂ := List.mem_of_mem_drop h₁
      unfold List.getD at h₂
      cases hget : (r.slEn d)[(r.slEn d).length - 2]? with
      | none => rw [hget] at h₂; simp at h₂
      | some e => rw [hget] at h₂; exact Or.inl (GE e (List.mem_of_getElem? hget) it h₂)
    · obtain ⟨e, he, hx⟩ := List.mem_flatten.mp h₁
      exact Or.inl (GE e (List.mem_of_mem_drop ((List.dropLast_sublist _).subset
        ((List.dropLast_sublist _).subset he))) it hx)
  · obtain ⟨e, he, hx'⟩ := List.mem_flatten.mp hx
    exact Or.inl (G e he it hx')

section Shape

variable (hI : RunInv K r) (h : SLShape r d) (hFS : SLFaceShape r d)
  (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
  (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hdc : d < r.graph.count)
  (hFF : r.graph.F (r.graph.F d) = d)

include hI hFS hRR hdc in
/-- **No item before the steps is read in the removed entries** unless the graft of the hub holds its key and
side. -/
theorem sl_S_excl {it : RItem} (hit : it ∈ r.slS d) (hin : it ∈ r.slBs d ++ r.slA d ++ r.slSegU d)
    (hgh : ∀ g ∈ (r.slGh d).ritems, g.kside ≠ it.kside) : False := by
  have hc := sl_pre_count hI hFS hRR hdc it.kside
  have h0 : ksCount it.kside (r.slGh d).ritems = 0 := ksCount_eq_zero hgh
  have h1 : ksCount it.kside r.allItems ≤ 1 := count_ks_of_nodup hI.keyed.1 _
  have p1 : 0 < ksCount it.kside (r.slS d) := List.count_pos_iff.mpr (List.mem_map_of_mem hit)
  have p2 : 0 < ksCount it.kside (r.slBs d ++ r.slA d ++ r.slSegU d) :=
    List.count_pos_iff.mpr (List.mem_map_of_mem hin)
  simp only [ksCount_append] at p2
  omega

include hFF hRL in
omit hRR hdc in
/-- **The items of the hanging trees of the bigon are read in the stretches `B` and `A`.** -/
theorem sl_JI_items : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ it ∈ f.2.ritems, it ∈ r.slBs d ++ r.slA d := by
  intro f hf it hit
  have hA : r.slA d = stretchItemsOf ((r.stretches.lookup (r.graph.F d)).getD []) := by
    unfold Record.slA; rw [hRL]
  have hBs : r.slBs d = stretchItemsOf ((r.stretches.lookup d).getD []) := rfl
  have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
  have mem : ∀ {fs : List (Bool × RTree)}, f ∈ fs → it ∈ stretchItemsOf fs := fun hm =>
    List.mem_flatMap.mpr ⟨f, hm, hit⟩
  rw [hA, hBs]
  unfold DartCode.sbE₂ DartCode.sbE₁ at hJ hI'
  rcases List.mem_append.mp hf with hf | hf
  · by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte, hFF] at hJ
      rw [hJ] at hf; exact List.mem_append_left _ (mem hf)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hJ
      rw [hJ] at hf; exact List.mem_append_right _ (mem hf)
  · by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte] at hI'
      rw [hI'] at hf; exact List.mem_append_right _ (mem hf)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hI'
      rw [hI'] at hf; exact List.mem_append_left _ (mem hf)

include hFF hRL in
omit hRR hdc in
/-- The items of the hanging trees of the bigon, counted, are those of `B` and `A`. -/
theorem sl_JI_count (v : ℕ × Option Bool) :
    ksCount v (stretchItemsOf ((r.sbParts d).J ++ (r.sbParts d).I)) = ksCount v (r.slBs d) + ksCount v (r.slA d) := by
  have hA : r.slA d = stretchItemsOf ((r.stretches.lookup (r.graph.F d)).getD []) := by
    unfold Record.slA; rw [hRL]
  have hBs : r.slBs d = stretchItemsOf ((r.stretches.lookup d).getD []) := rfl
  have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
  rw [hA, hBs, hJ, hI']
  unfold DartCode.sbE₂ DartCode.sbE₁
  simp only [stretchItemsOf, List.flatMap_append, ksCount_append]
  by_cases hs : r.graph.shore.getD d false = true
  · simp only [hs, ↓reduceIte, hFF]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; omega

include h in
/-- **Re-keyed, an item keeps its key or moves it to `b + key`, flipping its side.** -/
theorem sl_rr_cases (it : RItem) : r.slRR d it = it ∨ (it.key < r.sbKeyBound ∧ ∃ s, it.side = some s ∧
    (r.slRR d it).key = r.sbKeyBound + it.key ∧ (r.slRR d it).side = some (!s)) := by
  set b := r.sbKeyBound
  have hpx : ∀ κ ∈ (r.sbParts d).vx.2, κ < b := fun κ hκ =>
    r.keys_lt_sbKeyBound _ (slX_mem h) _ (sbRerootAt_keys_sub _ _ _ _ _ hκ)
  have hpy : ∀ κ ∈ (r.sbParts d).vy.2, κ < b := fun κ hκ =>
    r.keys_lt_sbKeyBound _ (slY_mem h) _ (sbRerootAt_keys_sub _ _ _ _ _ hκ)
  have e₀ : r.slRR d it = RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) := rfl
  rw [e₀]
  rcases RItem.reroot_cases_sb b (r.sbParts d).vy.2 it with e₁ | ⟨hm, s, hs, hk, hsd⟩
  · rw [e₁]
    rcases RItem.reroot_cases_sb b (r.sbParts d).vx.2 it with e₂ | ⟨hm', s', hs', hk', hsd'⟩
    · exact Or.inl e₂
    · exact Or.inr ⟨hpx _ hm', s', hs', hk', hsd'⟩
  · have hn : (it.reroot b (r.sbParts d).vy.2).key ∉ (r.sbParts d).vx.2 := fun hm' => by
      have := hpx _ hm'; rw [hk] at this; omega
    rw [RItem.reroot_eq_self _ hn]
    exact Or.inr ⟨hpy _ hm, s, hs, hk, hsd⟩

include hI h in
/-- **The keys of the items before the steps**: below `b`, the key `2b`, or the keys of the graft at `Q_y`. -/
theorem sl_pre_keys : ∀ it ∈ r.slS d, it.key < r.sbKeyBound ∨ it.key = 2 * r.sbKeyBound ∨
    (2 * r.sbKeyBound + 1 ≤ it.key ∧ it.key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  intro it hit
  set b := r.sbKeyBound
  rcases sl_S_src it hit with h₁ | h₁
  · exact Or.inl (key_lt_allItems' h₁)
  · have hk := RTree.key_mem_keys_of_ritems _ it h₁
    have hlt : ∀ κ, 0 < (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ ∨
        0 < (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ → κ < b := fun κ hκ =>
      sl_seg_lt hI h (κ := κ) (by rcases hκ with hκ | hκ <;> omega)
    unfold Record.slGh at hk
    split at hk
    · rcases List.mem_cons.mp ((xgR_keys_subperm (2 * b) (r.sbParts d).sI.1
        ((r.sbParts d).J ++ (r.sbParts d).I)).subset hk) with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl (hlt _ (Or.inl (List.count_pos_iff.mpr e)))
    · set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
      have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
      rcases List.mem_append.mp (hyg.subset hk) with e | e
      · obtain ⟨i, hi, hie⟩ := List.mem_map.mp e
        have := List.mem_range.mp hi
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inl (hlt _ (Or.inr (List.count_pos_iff.mpr e)))

include hI h in
/-- The items of the graft of the hub are distinct by key and side. -/
theorem sl_gh_nodup : ((r.slGh d).ritems.map RItem.kside).Nodup := by
  set b := r.sbKeyBound
  have hLlt : ∀ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I), κ < b := fun κ hκ =>
    sl_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr hκ; omega)
  have hRlt : ∀ κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I), κ < b := fun κ hκ =>
    sl_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr hκ; omega)
  have hLn : (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := List.nodup_iff_count_le_one.mpr fun κ => by
    have := sl_seg_count hI h κ; omega
  have hRn : (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := List.nodup_iff_count_le_one.mpr fun κ => by
    have := sl_seg_count hI h κ; omega
  unfold Record.slGh
  split
  · have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
    refine RTree.ritems_ks_nodup _ (subperm_nodup hxg (List.nodup_cons.mpr ⟨fun hm => by
      have := hLlt _ hm; omega, hLn⟩))
  · set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
    have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
    have hksn : ks.Nodup := List.nodup_range.map fun i j hij => by simpa using hij
    have hksm : ∀ κ ∈ ks, 2 * b + 1 ≤ κ := by
      intro κ hκ
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ
      omega
    exact RTree.ritems_ks_nodup _ (subperm_nodup hyg (List.nodup_append.mpr ⟨hksn, hRn,
      fun a ha b' hb' e => by subst e; have := hksm a ha; have := hRlt a hb'; omega⟩))

include hI h hFS hRR hdc hRL hFF in
/-- **The items before the steps are distinct.** -/
theorem sl_pre_nodup : ((r.slS d).map RItem.kside).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro v
  have hc := sl_pre_count hI hFS hRR hdc v
  set b := r.sbKeyBound
  have hold : ksCount v r.allItems ≤ 1 := count_ks_of_nodup hI.keyed.1 v
  show ksCount v (r.slS d) ≤ 1
  by_cases hv : v.1 < b
  · have hJI := sl_JI_count (r := r) (d := d) hRL hFF v
    have h3 : ksCount v (leftItems ((r.sbParts d).J ++ (r.sbParts d).I)) +
        ksCount v (rightItems ((r.sbParts d).J ++ (r.sbParts d).I)) =
        ksCount v (stretchItemsOf ((r.sbParts d).J ++ (r.sbParts d).I)) := by
      have := ((leftRightItems_perm ((r.sbParts d).J ++ (r.sbParts d).I)).map RItem.kside).count_eq v
      simpa only [List.map_append, List.count_append, ksCount] using this
    have hg : ksCount v (r.slGh d).ritems ≤ ksCount v (stretchItemsOf ((r.sbParts d).J ++ (r.sbParts d).I)) := by
      unfold Record.slGh
      split
      · show ksCount v (xgR (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).ritems ≤ _
        rw [xgR_ksCount _ _ _ v (by omega)]; omega
      · show ksCount v (ygR ((r.sbParts d).J ++ (r.sbParts d).I)
          ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i) (r.sbParts d).sL.1).ritems ≤ _
        rw [ygR_ksCount v _ _ _ (by simp) fun k hk => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
          omega]
        omega
    omega
  · have h0 : ksCount v r.allItems = 0 := ksCount_eq_zero fun it hit e => by
      have := key_lt_allItems' hit
      rw [← e] at hv
      exact hv (by simpa [RItem.kside] using this)
    have h1 := count_ks_of_nodup (sl_gh_nodup hI h) v
    omega

include hI h hFS hRR hdc hRL hFF in
/-- **The items before the steps, re-keyed, are distinct.** -/
theorem sl_rr_nodup : (((r.slS d).map (r.slRR d)).map RItem.keySide).Nodup := by
  rw [List.map_map]
  refine nodup_map_of_inj RItem.kside _ _ (sl_pre_nodup hI h hFS hRR hRL hdc hFF) fun a ha a' ha' e => ?_
  set b := r.sbKeyBound
  have ka := sl_pre_keys hI h a ha
  have ka' := sl_pre_keys hI h a' ha'
  simp only [Function.comp, RItem.keySide, Prod.mk.injEq] at e
  simp only [RItem.kside, Prod.mk.injEq]
  rcases sl_rr_cases h a with h₁ | ⟨l₁, s₁, hs₁, k₁, d₁⟩ <;>
    rcases sl_rr_cases h a' with h₂ | ⟨l₂, s₂, hs₂, k₂, d₂⟩
  · rw [h₁, h₂] at e; exact e
  · rw [h₁] at e; rw [k₂] at e; omega
  · rw [h₂] at e; rw [k₁] at e; omega
  · rw [k₁, k₂, d₁, d₂] at e
    refine ⟨by omega, ?_⟩
    rw [hs₁, hs₂]
    have := e.2
    simp only [Option.some.injEq, Bool.not_inj_iff] at this
    rw [this]

end Shape

end Record

/-! ## The items after the move -/

section Items

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

theorem mem_eraseIdx_of_ne_sl {α : Type} {l : List α} {i j : ℕ} (hi : i < l.length) (hij : i ≠ j) :
    l[i] ∈ l.eraseIdx j :=
  List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, hij, rfl⟩

/-- **Every item of a reading after the shaded doubled leaf is an item of a tree.** -/
theorem shadedLeafOp_itemsOfTrees {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters' decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems := by
  obtain ⟨-, hg, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, -, -, c, hfa⟩ | ⟨hfin, hvt, hst⟩
  · intro it hit
    unfold Record.allItems at hit
    rw [hfa] at hit
    simp at hit
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  obtain ⟨hRR, hF⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hF d hdc)).2]
  have hLc : r.graph.L d < r.graph.count := hI.facesNodup.2.1 _ hFS.W_mem _ hFS.L_mem
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  set b := r.sbKeyBound
  -- the new trees
  set ih := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy with hih
  set iu := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix with hiu
  set V' := r.vertexTrees.set ih ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1,
    r.slHubTree d) with hV'
  have hvt' : r'.vertexTrees = (V'.eraseIdx iu).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2) := hvt
  have hl : V'.length = r.vertexTrees.length := by simp [hV']
  have hih_lt : ih < r.vertexTrees.length := by rw [hih]; split; exacts [hS.ix_lt, hS.iy_lt]
  have hiu_lt : iu < r.vertexTrees.length := by rw [hiu]; split; exacts [hS.iy_lt, hS.ix_lt]
  have hne : ih ≠ iu := by rw [hih, hiu]; split; exacts [hS.ix_ne, hS.ix_ne.symm]
  have vmem : ∀ k (hk : k < V'.length), k ≠ iu → (V'[k]).2 ∈ r'.trees := by
    intro k hk hku
    refine List.mem_append_left _ ?_
    rw [hvt']
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, mem_eraseIdx_of_ne_sl hk hku, rfl⟩, rfl⟩
  have hhub : r.slHubTree d ∈ r'.trees := by
    have := vmem ih (by rw [hl]; exact hih_lt) hne
    simpa [hV'] using this
  have hhub' : ∀ it' ∈ (r.slHubTree d).ritems, it' ∈ r'.rtrees.flatMap RTree.ritems :=
    fun it' h' => List.mem_flatMap.mpr ⟨_, hhub, h'⟩
  have hHub := Record.sl_hub_items hI hS hcnt hfin
  -- an item with a key of a kept tree is left alone
  have keep : ∀ {it : RItem} {t : RTree}, t ∈ r'.trees → it ∈ t.ritems →
      (it.key ∈ r.sbOtherVKeys d ∨ it.key ∈ r.sbOtherSKeys d) →
      ∀ it' ∈ NormStep.applyAll (r.slParts d).steps [r.slRR d it], it' ∈ r'.rtrees.flatMap RTree.ritems := by
    intro it t htk hitt ho it' hit'
    have c := Record.sl_seg_count hI hS it.key
    have hpos : 0 < (r.sbOtherVKeys d).count it.key + (r.sbOtherSKeys d).count it.key := by
      rcases ho with ho | ho <;> (have := List.count_pos_iff.mpr ho; omega)
    obtain ⟨hu', nx', ny'⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := it.key) (by omega))
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
    have hrr : r.slRR d it = it := by
      unfold Record.slRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
    rw [hrr, Record.applyAll_untouched _ _ (fun x hx it₂ hit₂ => by rw [List.mem_singleton.mp hit₂]; exact hu' x hx)]
      at hit'
    rw [List.mem_singleton.mp hit']
    exact List.mem_flatMap.mpr ⟨t, htk, hitt⟩
  -- the graft route
  have ghR : ∀ it ∈ (r.slGh d).ritems, ∀ it' ∈ NormStep.applyAll (r.slParts d).steps [r.slRR d it],
      it' ∈ r'.rtrees.flatMap RTree.ritems := by
    intro it hit it' hit'
    obtain ⟨hrr, hmem⟩ := Record.sl_gh_items hI hS hcnt hfin it hit
    rw [hrr] at hit'
    exact hhub' _ (hHub it hmem it' hit')
  -- the exclusion of the removed entries
  have hLast : (r.slEn d).getLastD [] = r.slA d ++ r.slSegU d := by
    have hs := Record.sl_W_split hI hFS hRR hdc
    have e₁ : ∀ (a : List RItem) (m : List (List RItem)) (x y : List RItem),
        (a :: m ++ [x, y]).getLastD [] = y := by
      intro a m x y
      have : a :: m ++ [x, y] = (a :: m ++ [x]) ++ [y] := by simp
      rw [this, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
    rw [hs, e₁]
  intro it' hit'
  obtain ⟨x, hx, hit'x⟩ := List.mem_flatMap.mp (by
    rw [← NormStep.applyAll_eq_flatMap]; exact (Record.sl_allItems_sub ops test scale h hfin).subset hit')
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  rcases Record.sl_S_src it hit with hold | hgh
  swap
  · exact ghR it hgh it' hit'x
  obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hold)
  have hkt := RTree.key_mem_keys_of_ritems t it hitt
  have c := Record.sl_seg_count hI hS it.key
  -- an item with a key that the graft of the hub does not hold
  have notGh : (it.key < b ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) ∨
      (it.key < b ∧ r.graph.slSide d = true ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)) ∨
      (it.key < b ∧ r.graph.slSide d = false ∧ it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) →
      ∀ g ∈ (r.slGh d).ritems, g.kside ≠ it.kside := by
    intro hn g hg e
    have hk : g.key = it.key := congrArg Prod.fst e
    rcases Record.sl_gh_keys (r := r) (d := d) g hg with h₁ | ⟨hs₁, h₁⟩ | ⟨hs₁, h₁⟩ <;> rw [hk] at h₁
    · rcases hn with ⟨h₂, -⟩ | ⟨h₂, -⟩ | ⟨h₂, -⟩ <;> omega
    · rcases hn with ⟨-, h₂, -⟩ | ⟨-, -, h₂⟩ | ⟨-, hs₂, -⟩
      · exact h₂ h₁
      · exact h₂ h₁
      · rw [hs₁] at hs₂; cases hs₂
    · rcases hn with ⟨-, -, h₂⟩ | ⟨-, hs₂, -⟩ | ⟨-, -, h₂⟩
      · exact h₂ h₁
      · rw [hs₁] at hs₂; cases hs₂
      · exact h₂ h₁
  rcases List.mem_append.mp ht with hv | hs
  · obtain ⟨v, hvV, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvV
    have hgk : r.vertexTrees.getD k (0, .equality .nil) = r.vertexTrees[k] := List.getD_eq_getElem _ _ hk
    by_cases hkh : k = ih
    · -- the old tree of the hub
      have hT : r.vertexTrees[k].2 = if r.graph.slSide d then r.sbX d else r.sbY d := by
        rw [← hgk, hkh, hih]; split <;> rfl
      rw [hT] at hitt
      exact hhub' _ (hHub _ (Record.sl_hub_old_items hI hS hfin it hitt) it' hit'x)
    by_cases hku : k = iu
    · -- the tree of the leaf: excluded
      exfalso
      have hleaf : r.vertexTrees[k] = r.vertexTrees.getD (r.vertexTrees.findIdx fun v =>
          decide (r.graph.SameCycle r.graph.L v.1 d)) (0, .equality .nil) := by
        rw [← hgk, hku, hiu]
        congr 1
        unfold Record.sbParts
        dsimp only
        unfold DartCode.sbE₂ DartCode.sbE₁ DartCode.slSide
        split <;> simp only [hFF]
      have hin := sl_leaf_items_entry hd hu hI ha hFS it (by rw [← hleaf]; exact hitt)
      rw [hLast] at hin
      have hkey : it.key ∈ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
        have : r.vertexTrees[k].2 = if r.graph.slSide d then r.sbY d else r.sbX d := by
          rw [← hgk, hku, hiu]; split <;> rfl
        rw [← this]; exact hkt
      have hpos : 0 < (r.sbX d).keys.count it.key + (r.sbY d).keys.count it.key := by
        split at hkey <;> (have := List.count_pos_iff.mpr hkey; omega)
      have hlt0 : it.key < b ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧
          it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
        refine ⟨Record.sl_seg_lt hI hS (by omega), fun hm => ?_, fun hm => ?_⟩
        · have := List.count_pos_iff.mpr hm; omega
        · have := List.count_pos_iff.mpr hm; omega
      have hin' : it ∈ r.slBs d ++ r.slA d ++ r.slSegU d := by
        rcases List.mem_append.mp hin with h₁ | h₁
        · exact List.mem_append_left _ (List.mem_append_right _ h₁)
        · exact List.mem_append_right _ h₁
      exact Record.sl_S_excl hI hFS hRR hdc hit hin' (notGh (Or.inl hlt0))
    · -- another vertex tree
      have hk' : k < V'.length := by rw [hl]; exact hk
      have hV'k : V'[k] = r.vertexTrees[k] := by
        simp only [hV']; rw [List.getElem_set_ne (Ne.symm hkh)]
      refine keep (t := r.vertexTrees[k].2) (by have := vmem k hk' hku; rwa [hV'k] at this) hitt (Or.inl ?_) it' hit'x
      refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
      · have hx₁ : k ≠ (r.sbParts d).ix := fun e' => by
          rw [hih, hiu] at *; split at hkh <;> split at hku <;> simp_all
        have hy₁ : k ≠ (r.sbParts d).iy := fun e' => by
          rw [hih, hiu] at *; split at hkh <;> split at hku <;> simp_all
        simp [hk, hx₁, hy₁]
      · rw [hgk]; exact hkt
  · obtain ⟨s₀, hsS, hts⟩ := List.mem_flatMap.mp hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hts
    by_cases hks : ubKeep r.graph d s₀.1 = true
    · refine keep (t := f.2) ?_ hitt (Or.inr ?_) it' hit'x
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(rankBelow (ubKeep r.graph d) s₀.1, s₀.2), ?_,
          List.mem_map.mpr ⟨f, hf, rfl⟩⟩)
        rw [hst]
        exact List.mem_map.mpr ⟨s₀, List.mem_filter.mpr ⟨hsS, hks⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨s₀, List.mem_filter.mpr ⟨hsS, hks⟩, List.mem_flatMap.mpr ⟨f, hf, hkt⟩⟩
    · have hfJI : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := hS.removed.subset
        (List.mem_flatMap.mpr ⟨s₀, List.mem_filter.mpr ⟨hsS, by simpa using hks⟩, hf⟩)
      have hin := Record.sl_JI_items (r := r) (d := d) hRL hFF f hfJI it hitt
      have hfk : it.key ∈ (if f.1 then rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) else
          leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)) := by
        split
        · rename_i h1
          exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hfJI, by simp [h1]⟩, hkt⟩
        · rename_i h1
          exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hfJI, by simp [h1]⟩, hkt⟩
      cases hside : r.graph.slSide d <;> cases hf1 : f.1
      · -- the hub is `y`, the tree of the left side goes with the leaf: excluded
        exfalso
        rw [hf1] at hfk
        simp only [Bool.false_eq_true, ↓reduceIte] at hfk
        have := List.count_pos_iff.mpr hfk
        refine Record.sl_S_excl hI hFS hRR hdc hit (List.mem_append_left _ hin) (notGh ?_)
        refine Or.inr (Or.inr ⟨Record.sl_seg_lt hI hS (by omega), hside, fun hm => ?_⟩)
        have := List.count_pos_iff.mpr hm; omega
      · -- the hub is `y`, the tree of the right side goes into its graft
        have hm : it ∈ (r.slGh d).ritems := by
          unfold Record.slGh; rw [hside]
          exact ygR_ritems_right _ _ _ f hfJI hf1 it hitt
        exact ghR it hm it' hit'x
      · -- the hub is `x`, the tree of the left side goes into its graft
        have hm : it ∈ (r.slGh d).ritems := by
          unfold Record.slGh; rw [hside]
          exact xgR_ritems_left _ _ _ f hfJI hf1 it hitt
        exact ghR it hm it' hit'x
      · -- the hub is `x`, the tree of the right side goes with the leaf: excluded
        exfalso
        rw [hf1] at hfk
        simp only [↓reduceIte] at hfk
        have := List.count_pos_iff.mpr hfk
        refine Record.sl_S_excl hI hFS hRR hdc hit (List.mem_append_left _ hin) (notGh ?_)
        refine Or.inr (Or.inl ⟨Record.sl_seg_lt hI hS (by omega), hside, fun hm => ?_⟩)
        have := List.count_pos_iff.mpr hm; omega

/-- **The items after the shaded doubled leaf are keyed.** -/
theorem shadedLeafOp_itemsKeyed {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters' decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (h : shadedLeafOpAt ops test scale r d = some r') : r'.ItemsKeyed := by
  refine itemsKeyed_of ?_ (shadedLeafOp_itemsOfTrees ops test scale hd hu hI ha h)
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, -, -, c, hfa⟩ | ⟨hfin, -, -⟩
  · unfold Record.allItems; rw [hfa]; simp
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  obtain ⟨hRR, hF⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hF d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  obtain ⟨wx, mx⟩ := RTree.norm_written (r.slTx d) ((r.sbParts d).sLL.2, F₀)
  obtain ⟨wy, my⟩ := RTree.norm_written (r.slTy d) (r.slParts d).nx.2.1
  rw [← Record.slParts_nx] at wx mx
  rw [← Record.slParts_ny] at wy my
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hW : KeysIn (writtenKeys (r.slParts d).steps) F₀ (r.slParts d).ny.2.1.2 := by
    rw [hsteps, writtenKeys_append]
    exact wx.append wy mx my
  have hfresh : ∀ it ∈ (r.slS d).map (r.slRR d), it.key ∉ writtenKeys (r.slParts d).steps := by
    intro it hit hm
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hit
    have := (hW.2 _ hm).1
    have ka := Record.sl_pre_keys hI hS a ha'
    rcases Record.sl_rr_cases hS a with e' | ⟨l₁, -, -, k₁, -⟩
    · rw [e'] at this; simp only [F₀] at this; omega
    · rw [k₁] at this; simp only [F₀] at this; omega
  have hn := applyAll_keySide_nodup (r.slParts d).steps _
    (Record.sl_rr_nodup hI hS hFS hRR hRL hdc hFF) hfresh hW.1
  have hn' : ((NormStep.applyAll (r.slParts d).steps ((r.slS d).map (r.slRR d))).map RItem.kside).Nodup := hn
  exact hn'.sublist ((Record.sl_allItems_sub ops test scale h hfin).map _)

end Items

end SymPlGH.Paper.Section14Record
