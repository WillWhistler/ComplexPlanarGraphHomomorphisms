module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvItems

/-!
# The items of the readings after the clearing name the trees (proof of Lemma 14.23)

Every item of a reading after the clearing is an item of a tree (`clear_itemsOfTrees`): the items outside the
sectors of the vertex lie in the other trees, the new items in the chains. They are keyed (`clear_itemsKeyed`): the
new items have distinct keys and sides, and no item outside the sectors of the vertex shares one with them. Every entry
starts with the items of its stretch (`clear_entriesStart`): the stretch on the edge of `x` ends with the grafts, which
start the sector after `x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped List

section Fields

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))
  {F : Record} (htr : F.rtrees = (r.clearBase x ch gp ws).rtrees)
  (hfaces : F.faces.map (fun f => (f.1, f.2.1)) =
    r.faces.map (fun f => (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f)))

include hs hS in
theorem rest_tree {it : RItem} (hit : it ∈ r.restItems x) :
    ∃ T ∈ r.otherTrees x, it ∈ T.ritems := by
  have hall := restItems_sub hS.facesNodup.2.2 hit
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  rcases List.mem_cons.mp ((rtrees_perm_hub hs.hub_lt).subset hT) with rfl | h
  · exact absurd rfl (rest_not_hub hs hS hit hiT)
  · exact ⟨T, h, hiT⟩

theorem chain_tree {r : Record} {x : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (hi : r.hubIndex x < r.vertexTrees.length) {c : RTree} (hc : c ∈ ch) :
    ∃ T ∈ (r.clearBase x ch gp ws).rtrees, c.ritems ⊆ T.ritems := by
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).symm
  rw [← List.takeWhile_append_dropWhile (p := fun t : RTree => t.cornerNames.isEmpty) (l := ch)] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ⟨c, hp.subset (List.mem_append_right _ (List.mem_cons_of_mem _ hc)), fun _ h => h⟩
  · refine ⟨_, hp.subset (List.mem_append_right _ List.mem_cons_self), fun it h => ?_⟩
    rw [RTree.ritems_collapse]
    exact List.mem_flatMap.mpr ⟨c, hc, h⟩

include hs hS hd hm hx htr hfaces in
/-- **Every item of a reading after the clearing is an item of a tree.** -/
theorem clear_itemsOfTrees : ∀ it ∈ F.allItems, it ∈ F.rtrees.flatMap RTree.ritems := by
  intro it hit
  rw [htr]
  rcases List.mem_append.mp ((clear_allItems_perm hs hS hd hm hx hfaces).subset hit) with h | h
  · obtain ⟨T, hT, hiT⟩ := rest_tree hs hS h
    exact List.mem_flatMap.mpr ⟨T, (clearBase_rtrees_perm hs.hub_lt).symm.subset (List.mem_append_left _ hT), hiT⟩
  · obtain ⟨c, hc, hic⟩ := newItems_chains hs hS hd hm hx h
    obtain ⟨T, hT, hsub⟩ := chain_tree (gp := gp) (ws := ws) hs.hub_lt hc
    exact List.mem_flatMap.mpr ⟨T, hT, hsub hic⟩

include hs hS hd hm hx htr hfaces in
/-- **The items of the readings after the clearing are keyed.** -/
theorem clear_itemsKeyed : F.ItemsKeyed := by
  refine ⟨?_, fun it hit => ?_⟩
  · have hp := (clear_allItems_perm hs hS hd hm hx hfaces).map RItem.ks
    refine hp.nodup_iff.mpr ?_
    rw [List.map_append]
    have hr : ((r.restItems x).map RItem.ks).Nodup := by
      have := ((cvAllItems_perm x hS.facesNodup.2.2).map RItem.ks).nodup_iff.mp hS.keyed.1
      rw [List.map_append] at this
      exact this.of_append_left
    refine List.nodup_append.mpr ⟨hr, newItems_ks_nodup hs hS hd hm hx, fun a ha b hb hab => ?_⟩
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hb
    simp only [RItem.ks, Prod.mk.injEq] at hab
    obtain ⟨hk, hsd⟩ := hab
    have hall := restItems_sub hS.facesNodup.2.2 hit
    have hlt := Record.itemKey_lt_freshKey hall
    obtain ⟨c, hc, hic⟩ := newItems_chains hs hS hd hm hx hit'
    obtain ⟨hcn, hcb, hsh⟩ := chains_keys hs hS hd
    cases hs' : it'.side with
    | some sd =>
      have := (hsh c hc).ritems_key it' hic sd hs'
      omega
    | none =>
      have hκ : it.key ∈ r.readoutKeys := (hS.keyed.2 it hall).2 (by rw [hsd, hs'])
      obtain ⟨T, hT, hκT⟩ := List.mem_flatMap.mp hκ
      have hck : it'.key ∈ ch.flatMap RTree.keys := List.mem_flatMap.mpr ⟨c, hc, RTree.ritems_keys c it' hic⟩
      have hcv := hcb _ hck (by omega)
      have hbase := (cvTree_facts hs hS).2.2.2.2 _ hcv
      simp only [keyBase, show it'.key < r.freshKey by omega, ite_true] at hbase
      have hTt : T = r.hubTree x := tree_eq_of_key hS.keysNodup hT (hubTree_mem hs)
        (RTree.readoutKeys_keys hκT) (hk ▸ hbase)
      subst hTt
      obtain ⟨z, hz⟩ := (RTree.cvRitems_kinds _).2.2 _ hκT
      exact rest_not_hub hs hS hit hz (by simp [hsd, hs'])
  · obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (clear_itemsOfTrees hs hS hd hm hx htr hfaces it hit)
    obtain ⟨a, -, -⟩ := RTree.cvRitems_kinds T
    have hTt : T ∈ F.trees := hT
    refine ⟨fun h => List.mem_flatMap.mpr ⟨T, hTt, (a it hiT).1 h⟩, fun h => List.mem_flatMap.mpr ⟨T, hTt, (a it hiT).2 h⟩⟩

/-! ## The entries start with the stretches -/

theorem faceSlots_fst {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) :
    (faceSlots f).map (fun q => q.1.1) = f.1 := by
  unfold faceSlots
  rw [show (fun q : (ℕ × ℕ) × List RItem => q.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by simp [hl]), List.map_fst_zip (by simp)]

theorem zip_map_same {α β γ : Type} (g : α → β) (φ : α → γ) : ∀ l : List α,
    (l.map g).zip (l.map φ) = l.map fun a => (g a, φ a)
  | [] => rfl
  | a :: l => by simp [zip_map_same g φ l]

theorem zip_faceSlots {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length)
    (φ : (ℕ × ℕ) × List RItem → List RItem) :
    f.1.zip ((faceSlots f).map φ) = (faceSlots f).map fun q => (q.1.1, φ q) := by
  conv_lhs => rw [← faceSlots_fst hl]
  exact zip_map_same _ _ _

theorem splitCorners_head_free : ∀ (X Y : List CTok), (∀ t ∈ X, t.notCorner = true) →
    (splitCorners (X ++ Y)).headD [] = X ++ (splitCorners Y).headD []
  | [], Y, _ => rfl
  | t :: X, Y, h => by
    have ht := h t List.mem_cons_self
    rw [List.cons_append, CTok.splitCorners_cons (fun c e => by subst e; simp [CTok.notCorner] at ht)]
    simp only [List.headD_cons]
    rw [splitCorners_head_free X Y fun u hu => h u (List.mem_cons_of_mem _ hu)]
    rfl

theorem toks_free {c : RTree} (hc : c.cornerNames.isEmpty = true) : ∀ t ∈ c.toks, t.notCorner = true := by
  intro t ht
  rw [RTree.toks_oatoms] at ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  cases a with
  | corner k =>
    have : k ∈ cornersOf c.oatoms := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
    rw [RTree.cornersOf_oatoms] at this
    simp at hc; rw [hc] at this; simp at this
  | _ => rfl

/-- **The grafts start the sector after the root**: the items of the leading chains without corner leaf start the
first sector of the contour of the chains. -/
theorem grafts_prefix : ∀ (ch : List RTree) (gp : List (Option ℕ)),
    (ch.takeWhile fun t => t.cornerNames.isEmpty).flatMap RTree.ritems <+:
      secItems ((splitCorners (chainToks ch gp)).headD [])
  | [], _ => List.nil_prefix
  | [c], _ => by
    by_cases hc : c.cornerNames.isEmpty = true
    · simp only [List.takeWhile, hc, chainToks, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show c.toks = c.toks ++ [] from (List.append_nil _).symm, splitCorners_head_free _ _ (toks_free hc)]
      simp [splitCorners, secItems_toks]
    · simp only [List.takeWhile, show c.cornerNames.isEmpty = false by simpa using hc]
      exact List.nil_prefix
  | c :: c' :: cs, g :: gs => by
    by_cases hc : c.cornerNames.isEmpty = true
    · simp only [List.takeWhile, hc, chainToks, List.flatMap_cons]
      rw [splitCorners_head_free _ _ (toks_free hc), cvSecItems_append, secItems_toks]
      have ih := grafts_prefix (c' :: cs) gs
      rw [CTok.splitCorners_cons (fun k => by simp)]
      simp only [List.headD_cons]
      rw [show secItems (CTok.gap g :: (splitCorners (chainToks (c' :: cs) gs)).headD []) =
        secItems ((splitCorners (chainToks (c' :: cs) gs)).headD []) by simp [secItems]]
      exact List.prefix_append_right_inj _ |>.mpr ih
    · simp only [List.takeWhile, show c.cornerNames.isEmpty = false by simpa using hc]
      exact List.nil_prefix
  | c :: c' :: cs, [] => by
    by_cases hc : c.cornerNames.isEmpty = true
    · simp only [List.takeWhile, hc, chainToks, List.flatMap_cons]
      rw [splitCorners_head_free _ _ (toks_free hc), cvSecItems_append, secItems_toks]
      exact List.prefix_append_right_inj _ |>.mpr (grafts_prefix (c' :: cs) [])
    · simp only [List.takeWhile, show c.cornerNames.isEmpty = false by simpa using hc]
      exact List.nil_prefix

include hs hS hd hm hx hfaces in
/-- **Every entry after the clearing starts with the items of the stretch on its edge.** -/
theorem clear_entriesStart (hgr : F.graph = r.graph)
    (hst : F.stretches = appendStretch r.stretches (r.graph.R x)
      ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))) :
    F.EntriesStart := by
  intro f' hf' a ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf'
  have hkN : k < r.faces.length := by have := congrArg List.length hfaces; simp at this; omega
  have hcomp := congrArg (fun L => L[k]?) hfaces
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkN, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hcomp
  obtain ⟨h₁, h₂⟩ := hcomp
  set f := r.faces[k]
  have hf : f ∈ r.faces := List.getElem_mem hkN
  have hl := hS.facesNodup.2.2 f hf
  rw [h₁, h₂, clearEntries, zip_faceSlots hl] at ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  simp only [hgr]
  change F.stretchItems (r.graph.R q.1.1) <+: _
  have hold : r.stretchItems (r.graph.R q.1.1) <+: q.2 := by
    have := hS.entriesStart f hf (q.1.1, q.2) (by
      rw [show f.2.1 = (faceSlots f).map Prod.snd from (faceSlots_snd hl).symm, zip_faceSlots hl]
      exact List.mem_map_of_mem (f := fun q => (q.1.1, q.2)) hq)
    exact this
  have hq₁ : q.1.1 < r.graph.count := by
    have : q.1.1 ∈ f.1 := by rw [← faceSlots_fst hl]; exact List.mem_map_of_mem hq
    exact hS.facesNodup.2.1 f hf _ this
  have htk : q.2.take (r.stretchItems (r.graph.R q.1.1)).length = r.stretchItems (r.graph.R q.1.1) := by
    obtain ⟨t, ht⟩ := hold; rw [← ht]; simp
  by_cases hqx : q.1.1 = x
  · have hs0 : r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) = some 0 := by
      obtain ⟨hl₁, -⟩ := hub_secs_length hs hS hd hm hx
      rw [hs.graftSlot f hf q hq hqx, hl₁]
      unfold DartCode.sectorOf
      rw [List.range_eq_range', show (r.hubSecs x).length = (r.hubSecs x).length - 1 + 1 by omega]
      simp [List.range']
    have hstr : F.stretchItems (r.graph.R q.1.1) = r.stretchItems (r.graph.R q.1.1) ++
        (ch.takeWhile fun t => t.cornerNames.isEmpty).flatMap RTree.ritems := by
      rw [hqx]
      simp only [Record.stretchItems, hst]
      rw [appendStretch_lookup_self, List.flatMap_append]
      congr 1
      simp [flatMap_map']
    have hce : clearEntry r x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2 =
        q.2.take (r.stretchItems (r.graph.R q.1.1)).length ++ secItems ((splitCorners (chainToks ch gp)).getD 0 []) := by
      unfold clearEntry; rw [hs0]
    rw [hstr, hce, htk]
    refine List.prefix_append_right_inj _ |>.mpr ?_
    have := grafts_prefix ch gp
    obtain ⟨s₀, ss, e⟩ := splitCorners_eq_cons (chainToks ch gp)
    rw [e] at this ⊢
    simpa using this
  · have hne : r.graph.R q.1.1 ≠ r.graph.R x := fun e => hqx (by
      have := congrArg r.graph.R e
      rwa [(hs.R_inv _ hq₁).2, (hs.R_inv _ hs.x_lt).2] at this)
    have hsi : F.stretchItems (r.graph.R q.1.1) = r.stretchItems (r.graph.R q.1.1) := by
      simp only [Record.stretchItems, hst, appendStretch_lookup_ne _ _ hne]
    rw [hsi]
    unfold clearEntry
    split
    · rw [htk]; exact List.prefix_append _ _
    · exact hold

end Fields

end SymPlGH.Paper.Section14Record
