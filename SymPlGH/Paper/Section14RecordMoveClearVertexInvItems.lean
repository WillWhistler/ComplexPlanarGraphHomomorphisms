module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFinal

/-!
# The items of the readings after the clearing of a vertex (proof of Lemma 14.23)

After the clearing, the entry of a dart whose sector is the white corner `j` of the vertex seen from `x` reads its
stretch items, then the items of the sector `j` of the cleared tree; the other entries are kept. So the items of the
readings are those outside the sectors of the vertex and the items of the sectors of the cleared tree, each sector
read at most once (`clear_allItems_perm`); they name the trees (`clearVertex_itemsKeyed`, `clearVertex_itemsOfTrees`),
and every entry starts with the items of its stretch, the stretch on the edge of `x` ending with the grafts
(`clearVertex_entriesStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped List

/-! ## Stretches with more hanging trees -/

theorem appendStretch_nil (d : ℕ) (more : List (Bool × RTree)) :
    appendStretch [] d more = if more = [] then [] else [(d, more)] := by
  simp [appendStretch]

theorem appendStretch_cons (s : ℕ × List (Bool × RTree)) (ss : List (ℕ × List (Bool × RTree))) (d : ℕ)
    (more : List (Bool × RTree)) :
    appendStretch (s :: ss) d more =
      if s.1 = d then (s.1, s.2 ++ more) :: ss else s :: appendStretch ss d more := by
  unfold appendStretch
  by_cases h : s.1 = d
  · have hf : (s :: ss).findIdx (fun s => s.1 == d) = 0 := by rw [List.findIdx_cons]; simp [h]
    simp only [hf, h, ite_true, List.length_cons, Nat.zero_lt_succ, List.modify_zero_cons]
  · have hf : (s :: ss).findIdx (fun s => s.1 == d) = ss.findIdx (fun s => s.1 == d) + 1 := by
      rw [List.findIdx_cons]; simp [h]
    simp only [h, ite_false, hf, List.length_cons, Nat.add_lt_add_iff_right]
    split_ifs with h₁ h₂
    · rfl
    · simp
    · simp

theorem appendStretch_lookup_ne : ∀ (ss : List (ℕ × List (Bool × RTree))) {d d' : ℕ} (more : List (Bool × RTree)),
    d' ≠ d → (appendStretch ss d more).lookup d' = ss.lookup d'
  | [], d, d', more, h => by
    rw [appendStretch_nil]; split_ifs
    · rfl
    · simp [List.lookup, show (d' == d) = false by simpa using h]
  | s :: ss, d, d', more, h => by
    rw [appendStretch_cons]
    split_ifs with hs
    · simp only [List.lookup]
      split <;> simp_all
    · simp only [List.lookup]
      split
      · rfl
      · exact appendStretch_lookup_ne ss more h

theorem appendStretch_lookup_self : ∀ (ss : List (ℕ × List (Bool × RTree))) (d : ℕ) (more : List (Bool × RTree)),
    ((appendStretch ss d more).lookup d).getD [] = (ss.lookup d).getD [] ++ more
  | [], d, more => by
    rw [appendStretch_nil]; split_ifs with h
    · simp [h]
    · simp [List.lookup]
  | s :: ss, d, more => by
    rw [appendStretch_cons]
    split_ifs with hs
    · have e : (d == s.1) = true := by simp [hs]
      simp only [List.lookup, e, Option.getD_some]
    · have : (d == s.1) = false := by rw [beq_eq_false_iff_ne]; exact fun e => hs e.symm
      simp only [List.lookup, this]
      exact appendStretch_lookup_self ss d more

/-! ## Items of contours -/

theorem cvSecItems_append (A B : List CTok) : secItems (A ++ B) = secItems A ++ secItems B := by
  simp [secItems, List.filterMap_append]

theorem secItems_splitCorners : ∀ T : List CTok, secItems T = (splitCorners T).flatMap secItems
  | [] => by simp [splitCorners, secItems]
  | .corner c :: T => by
    simp only [splitCorners, List.flatMap_cons]
    rw [show secItems (CTok.corner c :: T) = secItems T by simp [secItems], secItems_splitCorners T]
    simp [secItems]
  | .item it :: T => by
    rw [CTok.splitCorners_cons (fun c => by simp)]
    obtain ⟨s, ss, e⟩ := splitCorners_eq_cons T
    have ih := secItems_splitCorners T
    rw [e] at ih ⊢
    simp only [List.headD_cons, List.tail_cons, List.flatMap_cons] at ih ⊢
    rw [show secItems (CTok.item it :: T) = it :: secItems T by simp [secItems], ih]
    simp [secItems]
  | .gap g :: T => by
    rw [CTok.splitCorners_cons (fun c => by simp)]
    obtain ⟨s, ss, e⟩ := splitCorners_eq_cons T
    have ih := secItems_splitCorners T
    rw [e] at ih ⊢
    simp only [List.headD_cons, List.tail_cons, List.flatMap_cons] at ih ⊢
    rw [show secItems (CTok.gap g :: T) = secItems T by simp [secItems], ih]
    simp [secItems]

theorem secItems_toks (c : RTree) : secItems c.toks = c.ritems := by
  rw [RTree.toks_oatoms, secItems_atomToks, RTree.ritems_oatoms]

theorem secItems_chainToks : ∀ (L : List RTree) (gl : List (Option ℕ)), secItems (chainToks L gl) = L.flatMap RTree.ritems
  | [], _ => rfl
  | [c], _ => by simp [chainToks, secItems_toks]
  | c :: c' :: cs, g :: gs => by
    simp only [chainToks, cvSecItems_append, List.flatMap_cons]
    rw [show secItems (CTok.gap g :: chainToks (c' :: cs) gs) = secItems (chainToks (c' :: cs) gs) by
      simp [secItems], secItems_chainToks (c' :: cs) gs, secItems_toks]
    simp
  | c :: c' :: cs, [] => by
    simp only [chainToks, cvSecItems_append, List.flatMap_cons]
    rw [secItems_chainToks (c' :: cs) [], secItems_toks]
    simp

mutual
theorem RTree.ritems_keys : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs => RForest.ritems_keys cs
  | .crossing key p inv c => by
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · simp [RTree.keys]
    · exact List.mem_cons_of_mem _ (RTree.ritems_keys c it hit)
    · simp [RTree.keys]
  | .readout key _ _ _ => by intro it hit; simp [RTree.ritems] at hit; subst hit; simp [RTree.keys]
  | .corner _ => by intro it hit; simp [RTree.ritems] at hit

theorem RForest.ritems_keys : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil => by simp [RForest.ritems]
  | .cons t rest => by
    intro it hit
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact List.mem_append_left _ (RTree.ritems_keys t it hit)
    · exact List.mem_append_right _ (RForest.ritems_keys rest it hit)
end

mutual
theorem RTree.cvRitems_ks_nodup : ∀ (t : RTree), t.keys.Nodup → (t.ritems.map RItem.ks).Nodup
  | .equality cs, h => RForest.cvRitems_ks_nodup cs h
  | .crossing key p inv c, h => by
    simp only [RTree.keys, List.nodup_cons] at h
    have ih := RTree.cvRitems_ks_nodup c h.2
    simp only [RTree.ritems, List.map_cons, List.map_append, List.map_nil]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨ih, List.nodup_singleton _, ?_⟩⟩
    · intro hm
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
      rcases hm with ⟨it, hit, he⟩ | he
      · have := RTree.ritems_keys c it hit
        simp only [RItem.ks, Prod.mk.injEq] at he
        exact h.1 (he.1 ▸ this)
      · simp [RItem.ks] at he
    · intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      have := RTree.ritems_keys c it hit
      simp only [RItem.ks, Prod.mk.injEq] at hab
      exact h.1 (hab.1 ▸ this)
  | .readout _ _ _ _, _ => by simp [RTree.ritems]
  | .corner _, _ => by simp [RTree.ritems]

theorem RForest.cvRitems_ks_nodup : ∀ (cs : RForest), cs.keys.Nodup → (cs.ritems.map RItem.ks).Nodup
  | .nil, _ => by simp [RForest.ritems]
  | .cons t rest, h => by
    simp only [RForest.keys, List.nodup_append] at h
    simp only [RForest.ritems, List.map_append]
    refine List.nodup_append.mpr ⟨RTree.cvRitems_ks_nodup t h.1, RForest.cvRitems_ks_nodup rest h.2.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hb
    simp only [RItem.ks, Prod.mk.injEq] at hab
    exact h.2.2 _ (RTree.ritems_keys t i hi) _ (RForest.ritems_keys rest i' hi') hab.1
end

theorem flatMap_ritems_ks_nodup : ∀ (L : List RTree), (L.flatMap RTree.keys).Nodup →
    ((L.flatMap RTree.ritems).map RItem.ks).Nodup
  | [], _ => by simp
  | t :: L, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rw [List.flatMap_cons, List.map_append]
    refine List.nodup_append.mpr ⟨RTree.cvRitems_ks_nodup t h.1, flatMap_ritems_ks_nodup L h.2.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hb
    obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hi'
    simp only [RItem.ks, Prod.mk.injEq] at hab
    exact h.2.2 _ (RTree.ritems_keys t i hi) _ (List.mem_flatMap.mpr ⟨T, hT, RTree.ritems_keys T i' hiT⟩) hab.1

/-! ## Items and keys of trees -/

mutual
theorem RTree.cvRitems_kinds : ∀ (t : RTree),
    (∀ it ∈ t.ritems, (it.side.isSome → it.key ∈ t.crossingKeys) ∧ (it.side = none → it.key ∈ t.readoutKeys)) ∧
    (∀ κ ∈ t.crossingKeys, ∀ sd : Bool, ∃ p, (⟨κ, some sd, p⟩ : RItem) ∈ t.ritems) ∧
    (∀ κ ∈ t.readoutKeys, ∃ z, (⟨κ, none, z⟩ : RItem) ∈ t.ritems)
  | .equality cs => RForest.cvRitems_kinds cs
  | .crossing key p inv c => by
    obtain ⟨a, b, d⟩ := RTree.cvRitems_kinds c
    refine ⟨fun it hit => ?_, fun κ hκ sd => ?_, fun κ hκ => ?_⟩
    · simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | hit | rfl
      · simp [RTree.crossingKeys]
      · exact ⟨fun h => List.mem_cons_of_mem _ ((a it hit).1 h), fun h => by
          simpa [RTree.readoutKeys] using (a it hit).2 h⟩
      · simp [RTree.crossingKeys]
    · simp only [RTree.crossingKeys, List.mem_cons] at hκ
      rcases hκ with rfl | hκ
      · cases sd
        · exact ⟨p, by simp [RTree.ritems]⟩
        · exact ⟨p, by simp [RTree.ritems]⟩
      · obtain ⟨p', hp'⟩ := b κ hκ sd
        exact ⟨p', by simp [RTree.ritems, hp']⟩
    · simp only [RTree.readoutKeys] at hκ
      obtain ⟨z, hz⟩ := d κ hκ
      exact ⟨z, by simp [RTree.ritems, hz]⟩
  | .readout key k z dd => by
    refine ⟨fun it hit => ?_, fun κ hκ => by simp [RTree.crossingKeys] at hκ, fun κ hκ => ?_⟩
    · simp [RTree.ritems] at hit; subst hit; simp [RTree.readoutKeys]
    · simp [RTree.readoutKeys] at hκ; subst hκ; exact ⟨z, by simp [RTree.ritems]⟩
  | .corner _ => ⟨by simp [RTree.ritems], by simp [RTree.crossingKeys], by simp [RTree.readoutKeys]⟩

theorem RForest.cvRitems_kinds : ∀ (cs : RForest),
    (∀ it ∈ cs.ritems, (it.side.isSome → it.key ∈ cs.crossingKeys) ∧ (it.side = none → it.key ∈ cs.readoutKeys)) ∧
    (∀ κ ∈ cs.crossingKeys, ∀ sd : Bool, ∃ p, (⟨κ, some sd, p⟩ : RItem) ∈ cs.ritems) ∧
    (∀ κ ∈ cs.readoutKeys, ∃ z, (⟨κ, none, z⟩ : RItem) ∈ cs.ritems)
  | .nil => ⟨by simp [RForest.ritems], by simp [RForest.crossingKeys], by simp [RForest.readoutKeys]⟩
  | .cons t rest => by
    obtain ⟨a, b, d⟩ := RTree.cvRitems_kinds t
    obtain ⟨a', b', d'⟩ := RForest.cvRitems_kinds rest
    refine ⟨fun it hit => ?_, fun κ hκ sd => ?_, fun κ hκ => ?_⟩
    · simp only [RForest.ritems, List.mem_append] at hit
      rcases hit with hit | hit
      · exact ⟨fun h => by simp [RForest.crossingKeys, (a it hit).1 h],
          fun h => by simp [RForest.readoutKeys, (a it hit).2 h]⟩
      · exact ⟨fun h => by simp [RForest.crossingKeys, (a' it hit).1 h],
          fun h => by simp [RForest.readoutKeys, (a' it hit).2 h]⟩
    · simp only [RForest.crossingKeys, List.mem_append] at hκ
      rcases hκ with hκ | hκ
      · obtain ⟨p, hp⟩ := b κ hκ sd; exact ⟨p, by simp [RForest.ritems, hp]⟩
      · obtain ⟨p, hp⟩ := b' κ hκ sd; exact ⟨p, by simp [RForest.ritems, hp]⟩
    · simp only [RForest.readoutKeys, List.mem_append] at hκ
      rcases hκ with hκ | hκ
      · obtain ⟨z, hz⟩ := d κ hκ; exact ⟨z, by simp [RForest.ritems, hz]⟩
      · obtain ⟨z, hz⟩ := d' κ hκ; exact ⟨z, by simp [RForest.ritems, hz]⟩
end

theorem RTree.readoutKeys_keys {t : RTree} {κ : ℕ} (h : κ ∈ t.readoutKeys) : κ ∈ t.keys := by
  obtain ⟨z, hz⟩ := (RTree.cvRitems_kinds t).2.2 κ h
  exact RTree.ritems_keys t _ hz

theorem RTree.crossingKeys_keys {t : RTree} {κ : ℕ} (h : κ ∈ t.crossingKeys) : κ ∈ t.keys := by
  obtain ⟨p, hp⟩ := (RTree.cvRitems_kinds t).2.1 κ h false
  exact RTree.ritems_keys t _ hp

theorem RForest.cvRitems_ofTrees : ∀ L : List RTree, (RForest.ofTrees L).ritems = L.flatMap RTree.ritems
  | [] => rfl
  | t :: L => by simp [RForest.ofTrees, RForest.ritems, RForest.cvRitems_ofTrees L]

theorem RTree.ritems_collapse : ∀ L : List RTree, (RTree.collapse L).ritems = L.flatMap RTree.ritems
  | [] => by simp [RTree.collapse, RTree.ritems, RForest.ritems]
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by simp [RTree.collapse, RTree.ritems, RForest.cvRitems_ofTrees]

theorem pairwise_or' {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l →
    a ≠ b → R a b ∨ R b a
  | _, .nil, _, _, ha, _, _ => absurd ha (by simp)
  | _, @List.Pairwise.cons _ _ c l h hl, a, b, ha, hb, hne => by
    rcases List.mem_cons.mp ha with ea | ha'
    · rcases List.mem_cons.mp hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hne
      · rw [ea]; exact .inl (h b hb')
    · rcases List.mem_cons.mp hb with eb | hb'
      · rw [eb]; exact .inr (h a ha')
      · exact pairwise_or' hl ha' hb' hne

theorem tree_eq_of_key {l : List RTree} (hnd : (l.flatMap RTree.keys).Nodup) {T₁ T₂ : RTree} (h₁ : T₁ ∈ l)
    (h₂ : T₂ ∈ l) {κ : ℕ} (k₁ : κ ∈ T₁.keys) (k₂ : κ ∈ T₂.keys) : T₁ = T₂ := by
  by_contra hne
  have hp := (List.nodup_flatMap.mp hnd).2
  rcases pairwise_or' hp h₁ h₂ hne with h | h
  · exact h k₁ k₂
  · exact h k₂ k₁

/-! ## The items of the readings after the clearing -/

/-- The items of a slot after the clearing in a sector of the cleared tree. -/
def Record.newPart (r : Record) (x : ℕ) (secs : List (List CTok)) (q : (ℕ × ℕ) × List RItem) : List RItem :=
  match r.graph.sectorOf x secs.length (r.graph.R q.1.2) with
  | some j => secItems (secs.getD j [])
  | none => []

/-- The items in the sectors of the cleared tree, face by face. -/
def Record.newItems (r : Record) (x : ℕ) (secs : List (List CTok)) : List RItem :=
  r.faces.flatMap fun f => (faceSlots f).flatMap (r.newPart x secs)

section NewItems

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))

include hs hS hd hm hx in
theorem clearEntry_split (q : (ℕ × ℕ) × List RItem) :
    clearEntry r x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2 =
      r.restPart x q ++ r.newPart x (splitCorners (chainToks ch gp)) q := by
  obtain ⟨hl₁, -⟩ := hub_secs_length hs hS hd hm hx
  unfold clearEntry Record.newPart Record.restPart
  cases hsx : r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none =>
    have hρ : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) = none := by
      cases h : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
      | none => rfl
      | some j₀ =>
        have := sectorOf_back hs.orbit hm hx h
        rw [← hl₁, hsx] at this; simp at this
    simp [hρ]
  | some j =>
    have hρ := sectorOf_shift hs.orbit hs.orbit_inj hx (by rw [← hl₁]; exact hsx)
    simp [hρ, Record.slotK]

include hs hS hd hm hx in
theorem clear_allItems_perm {F : Record}
    (hfaces : F.faces.map (fun f => (f.1, f.2.1)) =
      r.faces.map (fun f => (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f))) :
    F.allItems ~ r.restItems x ++ r.newItems x (splitCorners (chainToks ch gp)) := by
  have e₁ : F.allItems = r.faces.flatMap fun f => (clearEntries r x (splitCorners (chainToks ch gp)) f).flatten := by
    unfold Record.allItems
    have := congrArg (fun L => L.flatMap fun p : List ℕ × List (List RItem) => p.2.flatten) hfaces
    simpa [List.flatMap_map] using this
  rw [e₁]
  unfold Record.restItems Record.newItems
  refine (flatMap_perm_congr _ fun f _ => ?_).trans (flatMap_append_perm' _ _ _)
  rw [clearEntries, ← List.flatMap_def]
  rw [List.flatMap_congr fun q _ => clearEntry_split hs hS hd hm hx q]
  exact flatMap_append_perm' _ _ _

include hs hS hd hm hx in
theorem newItems_chains {it : RItem} (h : it ∈ r.newItems x (splitCorners (chainToks ch gp))) :
    ∃ c ∈ ch, it ∈ c.ritems := by
  unfold Record.newItems at h
  obtain ⟨f, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨q, -, h⟩ := List.mem_flatMap.mp h
  unfold Record.newPart at h
  split at h
  · next j _ =>
    rw [List.getD_eq_getElem?_getD] at h
    cases hj : (splitCorners (chainToks ch gp))[j]? with
    | none => rw [hj] at h; simp [secItems] at h
    | some sj =>
      rw [hj] at h
      exact chainToks_items ch gp (splitCorners_sub _ sj (List.mem_of_getElem? hj) _ (mem_secItems h))
  · simp at h

end NewItems

/-! ## Each sector of the cleared tree is read at most once -/

theorem nodup_filterMap_inj {α β : Type} {f : α → Option β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') → (l.filterMap f).Nodup
  | [], _, _ => by simp
  | a :: l, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_filterMap_inj hnd.2 fun x hx y hy b h₁ h₂ =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b h₁ h₂
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hb => ?_, ih⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
      have := hinj a List.mem_cons_self y (List.mem_cons_of_mem _ hy) b hfa hfy
      subst this; exact hnd.1 hy

theorem flatMap_option_eq {α β : Type} (g : α → Option ℕ) (h : ℕ → List β) : ∀ l : List α,
    l.flatMap (fun q => match g q with | some j => h j | none => []) = (l.filterMap g).flatMap h
  | [] => rfl
  | q :: l => by
    rw [List.flatMap_cons, List.filterMap_cons, flatMap_option_eq g h l]
    cases g q <;> simp

theorem faceSlots_prev {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) :
    (faceSlots f).map (fun q => q.1.2) = f.1.rotate (f.1.length - 1) := by
  unfold faceSlots
  have h₁ : ((f.1.zip (f.1.rotate (f.1.length - 1))).zip f.2.1).map (fun q => q.1.2) =
      ((f.1.zip (f.1.rotate (f.1.length - 1))).map Prod.snd) := by
    rw [show (fun q : (ℕ × ℕ) × List RItem => q.1.2) = Prod.snd ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp [hl])]
  rw [h₁, List.map_snd_zip (by simp)]

theorem flatMap_flatMap' {α β γ : Type} (f : α → List β) (g : β → List γ) : ∀ l : List α,
    (l.flatMap f).flatMap g = l.flatMap fun a => (f a).flatMap g
  | [] => rfl
  | a :: l => by simp [List.flatMap_append, flatMap_flatMap' f g l]

theorem flatMap_map' {α β γ : Type} (h : α → β) (g : β → List γ) : ∀ l : List α,
    (l.map h).flatMap g = l.flatMap (fun a => g (h a))
  | [] => rfl
  | a :: l => by simp [flatMap_map' h g l]

section Once

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))

include hs hS hd hm hx in
/-- **The items in the sectors of the cleared tree have distinct keys and sides.** -/
theorem newItems_ks_nodup : ((r.newItems x (splitCorners (chainToks ch gp))).map RItem.ks).Nodup := by
  set secs := splitCorners (chainToks ch gp)
  set g : ℕ → Option ℕ := fun a' => r.graph.sectorOf x secs.length (r.graph.R a')
  set D := r.faces.flatMap fun f => (faceSlots f).map fun q => q.1.2
  have hD : r.newItems x secs = (D.filterMap g).flatMap fun j => secItems (secs.getD j []) := by
    unfold Record.newItems
    rw [← flatMap_option_eq g (fun j => secItems (secs.getD j [])), flatMap_flatMap']
    refine List.flatMap_congr fun f _ => ?_
    rw [flatMap_map']
    rfl
  have hDnd : D.Nodup := by
    have hp : D ~ r.faces.flatMap Prod.fst :=
      flatMap_perm_congr _ fun f hf => by
        rw [faceSlots_prev (hS.facesNodup.2.2 f hf)]; exact List.rotate_perm _ _
    exact hp.nodup_iff.mpr hS.facesNodup.1
  have hDlt : ∀ a ∈ D, a < r.graph.count := by
    intro a ha
    obtain ⟨f, hf, ha⟩ := List.mem_flatMap.mp ha
    have hl := hS.facesNodup.2.2 f hf
    rw [faceSlots_prev hl] at ha
    exact hS.facesNodup.2.1 f hf a ((List.rotate_perm _ _).subset ha)
  have hJ : (D.filterMap g).Nodup := nodup_filterMap_inj hDnd fun a ha a' ha' j h₁ h₂ => by
    have e₁ := (sectorOf_some h₁).2
    have e₂ := (sectorOf_some h₂).2
    have hR := e₁.symm.trans e₂
    have := congrArg r.graph.R hR
    rwa [(hs.R_inv a (hDlt a ha)).2, (hs.R_inv a' (hDlt a' ha')).2] at this
  have hsub : D.filterMap g ⊆ List.range secs.length := fun j hj => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hj
    exact List.mem_range.mpr (sectorOf_some ha).1
  obtain ⟨J', hJ', hJs⟩ := hJ.subperm hsub
  have hall : (List.range secs.length).flatMap (fun j => secItems (secs.getD j [])) = ch.flatMap RTree.ritems := by
    have : (List.range secs.length).map (fun j => secs.getD j []) = secs := by
      refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using h₁)]
    rw [← flatMap_map' (fun j => secs.getD j []) secItems, this, ← secItems_splitCorners, secItems_chainToks]
  have hnd₀ := flatMap_ritems_ks_nodup ch (chains_keys hs hS hd).1
  rw [hD]
  have h₁ := (hJ'.flatMap_right fun j => secItems (secs.getD j [])).map RItem.ks
  have h₂ := (hJs.flatMap fun j => secItems (secs.getD j [])).map RItem.ks
  rw [hall] at h₂
  exact h₁.nodup_iff.mp (h₂.nodup hnd₀)

end Once

end SymPlGH.Paper.Section14Record
