module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvTrees

/-!
# The unshaded bigon on records: the items after the vacuum step (Theorem 14.10, `The content`)

An item of a reading after the joined crossing is an old item of the same face, away from the joined crossing, or the
near side of the joined crossing in the disk, or its far side in the face beyond (`vac_items_cases`); no face reads
two items with the same key and side (`vac_items_nodup`). So the items stay keyed (`vacInv_keyed`) and are items of
the trees (`vacInv_itemsOfTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem nodup_pairs_snoc {A : List RItem} {x : RItem} (h : (A.map RItem.vacPair).Nodup) (hx : ∀ it ∈ A, it.key ≠ x.key) :
    ((A ++ [x]).map RItem.vacPair).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h, by simp, fun a ha b hb he => ?_⟩
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  exact hx it hit (congrArg Prod.fst he)

theorem nodup_pairs_mid {A B : List RItem} {x : RItem} (h : ((A ++ B).map RItem.vacPair).Nodup)
    (hx : ∀ it ∈ A ++ B, it.key ≠ x.key) : ((A ++ x :: B).map RItem.vacPair).Nodup := by
  have hp : ((A ++ x :: B).map RItem.vacPair).Perm (x.vacPair :: (A ++ B).map RItem.vacPair) := by
    simp only [List.map_append, List.map_cons]; exact List.perm_middle
  refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm => ?_, h⟩)
  obtain ⟨it, hit, he⟩ := List.mem_map.mp hm
  exact hx it hit (congrArg Prod.fst he)

/-- **The items after the joined crossing, face by face.** -/
theorem vac_items_cases (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    ∀ k < r.faces.length, (∀ it ∈ Record.faceReading ((r.vacTrees i M).faces.getD k ([], [], 0)),
      (it ∈ Record.faceReading (r.faces.getD k ([], [], 0)) ∧ r.VacAway i it) ∨
        (k = r.vacFaceIdx i ∧ it = r.vacNear i) ∨ (k = r.vacFaceIdx (r.graph.vacKb i) ∧ it = r.vacFar i)) ∧
      ((Record.faceReading ((r.vacTrees i M).faces.getD k ([], [], 0))).map RItem.vacPair).Nodup := by
  intro k hk
  have hS := C.stage
  obtain ⟨-, -, hoth, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, -, hB₀, hB₁, hBw⟩⟩ := vac_readings C M
  have hmem : r.faces.getD k ([], [], 0) ∈ r.faces := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have hnd := vac_pairs_face hS.keyed hmem
  by_cases hi : k = r.vacFaceIdx i
  · subst hi
    rw [hA₁]
    have hAn : (A.map RItem.vacPair).Nodup := by
      rw [hA₀, List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
    refine ⟨fun it hit => ?_, nodup_pairs_snoc hAn fun it hit => (hAw it hit).1⟩
    rcases List.mem_append.mp hit with h | h
    · exact Or.inl ⟨by rw [hA₀]; exact List.mem_append_left _ h, hAw it h⟩
    · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
  · by_cases hj : k = r.vacFaceIdx (r.graph.vacKb i)
    · subst hj
      rw [hB₁]
      have hYn : (((r.vacSplit i M).1 ++ B).map RItem.vacPair).Nodup := by
        rw [hB₀] at hnd
        refine List.Sublist.nodup (List.Sublist.map _ ?_) hnd
        rw [List.append_assoc]
        exact List.Sublist.append_left (List.sublist_append_right _ _) _
      refine ⟨fun it hit => ?_, nodup_pairs_mid hYn fun it hit => (hBw it hit).1⟩
      rcases List.mem_append.mp hit with h | h
      · exact Or.inl ⟨by rw [hB₀]; exact List.mem_append_left _ (List.mem_append_left _ h),
          hBw it (List.mem_append_left _ h)⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
        · exact Or.inl ⟨by rw [hB₀]; exact List.mem_append_right _ h, hBw it (List.mem_append_right _ h)⟩
    · obtain ⟨he, haw⟩ := hoth k hk hi hj
      rw [he]
      exact ⟨fun it hit => Or.inl ⟨hit, haw it hit⟩, hnd⟩

theorem allItems_eq_of_faces {r r' : Record}
    (h : r'.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1))) : r'.allItems = r.allItems := by
  have h' : r'.faces.map (fun f => f.2.1.flatten) = r.faces.map (fun f => f.2.1.flatten) := by
    have := congrArg (List.map fun x : List ℕ × List (List RItem) => x.2.flatten) h
    simp only [List.map_map] at this; exact this
  unfold Record.allItems
  exact flatMap_eq_of_map h'

theorem mem_allItems_face {r : Record} {it : RItem} (h : it ∈ r.allItems) :
    ∃ k < r.faces.length, it ∈ Record.faceReading (r.faces.getD k ([], [], 0)) := by
  obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact (faceReading_mem_iff _ _).mpr hit⟩

/-- **The trees' keys after the joined crossing**: the crossing keys lose only `κ` and gain `κQ`, the readout keys
stay. -/
theorem vac_keys_lists (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    (∀ κ' ∈ r.crossingKeys, (∀ x ∈ r.vacCross i, κ' ≠ x.1) → κ' ∈ (r.vacTrees i M).crossingKeys) ∧
      r.vacFreshKey ∈ (r.vacTrees i M).crossingKeys ∧ (r.vacTrees i M).readoutKeys = r.readoutKeys ∧
      (∀ it ∈ r.rtrees.flatMap RTree.ritems, (∀ x ∈ r.vacCross i, it.key ≠ x.1) →
        it ∈ (r.vacTrees i M).rtrees.flatMap RTree.ritems) ∧
      r.vacNear i ∈ (r.vacTrees i M).rtrees.flatMap RTree.ritems ∧
      r.vacFar i ∈ (r.vacTrees i M).rtrees.flatMap RTree.ritems := by
  obtain ⟨L, R, o, T, h₀, h₁, ho, hT, hc⟩ := vac_trees_lists C M
  obtain ⟨-, k₁, rk₁, ri₁, -⟩ := vacWrap_lists o T
  obtain ⟨-, k₂, rk₂, ri₂, -⟩ := vacWrap_lists o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)
  obtain ⟨ti, -, tk, tr, -⟩ := vacT_facts hT
  obtain ⟨qi, -, qk, qr, -⟩ := vacTop_facts r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb
  rw [← hc] at ti tk
  have eC : ∀ s : Record, s.crossingKeys = s.trees.flatMap RTree.crossingKeys := fun s => rfl
  have eR : ∀ s : Record, s.readoutKeys = s.trees.flatMap RTree.readoutKeys := fun s => rfl
  have eI : ∀ s : Record, s.rtrees.flatMap RTree.ritems = s.trees.flatMap RTree.ritems := fun s => rfl
  have sp : ∀ {β : Type} (g : RTree → List β) (X : RTree) (x : β),
      x ∈ (L ++ X :: R).flatMap g ↔ x ∈ L.flatMap g ∨ x ∈ g X ∨ x ∈ R.flatMap g := fun g X x => by
    simp [List.flatMap_append]
  have opt : ∀ {β : Type} (f : ℕ × ℕ × Bool → β) (y : β), y ∈ ((r.vacCross i).map f).toList →
      ∃ x ∈ r.vacCross i, y = f x := fun f y hy => by
    cases hcx : r.vacCross i with
    | none => rw [hcx] at hy; simp at hy
    | some x => rw [hcx] at hy; simp at hy; exact ⟨x, rfl, hy⟩
  refine ⟨fun κ' hκ' hne => ?_, ?_, ?_, fun it hit hne => ?_, ?_, ?_⟩
  · rw [eC, h₀, sp, k₁, tk, List.mem_append] at hκ'; rw [eC, h₁, sp, k₂, List.mem_append]
    rcases hκ' with h | (h | h) | h
    · exact Or.inl h
    · obtain ⟨x, hx, rfl⟩ := opt _ _ h; exact absurd rfl (hne x hx)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  · rw [eC, h₁, sp, k₂, qk]; simp
  · rw [eR, eR, h₀, h₁]; simp [List.flatMap_append, rk₁, rk₂, tr, qr]
  · rw [eI, h₀, sp, ri₁, ti, List.mem_append, List.mem_append] at hit; rw [eI, h₁, sp, ri₂, List.mem_append]
    rcases hit with h | ((h | h) | h) | h
    · exact Or.inl h
    · obtain ⟨x, hx, rfl⟩ := opt _ _ h; exact absurd rfl (hne x hx)
    · obtain ⟨x, hx, rfl⟩ := opt _ _ h; exact absurd rfl (hne x hx)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  · rw [eI, h₁, sp, ri₂, qi]; simp [Record.vacNear]
  · rw [eI, h₁, sp, ri₂, qi]; simp [Record.vacFar]

/-- **The items after the vacuum step are keyed and are items of the trees.** -/
theorem vacInv_keyed (C : VacCtx K letters r i kb kz ps) (M : Letter) {r' : Record}
    (hs : VacSame (r.vacTrees i M) r') :
    r'.ItemsKeyed ∧ ∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems := by
  have hS := C.stage
  have hA : r'.allItems = (r.vacTrees i M).allItems := allItems_eq_of_faces hs.faces
  have hT : r'.trees = (r.vacTrees i M).trees := by simp only [Record.trees, hs.vertexTrees, hs.stretches]
  have hCk : r'.crossingKeys = (r.vacTrees i M).crossingKeys := by unfold Record.crossingKeys; rw [hT]
  have hRk : r'.readoutKeys = (r.vacTrees i M).readoutKeys := by unfold Record.readoutKeys; rw [hT]
  have hRi : r'.rtrees.flatMap RTree.ritems = (r.vacTrees i M).rtrees.flatMap RTree.ritems := by
    rw [Record.vac_rtrees_eq_trees, Record.vac_rtrees_eq_trees, hT]
  obtain ⟨kc, kq, kr, ki, kn, kf⟩ := vac_keys_lists C M
  obtain ⟨hlen, -⟩ := vac_readings C M
  have hcase := vac_items_cases C M
  have gd : ∀ k (hk : k < (r.vacTrees i M).faces.length),
      (r.vacTrees i M).faces.getD k ([], [], 0) = (r.vacTrees i M).faces[k] := fun k hk => List.getD_eq_getElem _ _ hk
  have gd₀ : ∀ k (hk : k < r.faces.length), r.faces.getD k ([], [], 0) = r.faces[k] := fun k hk => List.getD_eq_getElem _ _ hk
  have nearK : (r.vacNear i).key = r.vacFreshKey := rfl
  have farK : (r.vacFar i).key = r.vacFreshKey := rfl
  have hold : ∀ it, it ∈ r.allItems → (it.side.isSome → it.key ∈ r.crossingKeys) ∧ (it.side = none → it.key ∈ r.readoutKeys) :=
    fun it h => hS.keyed.2 it h
  unfold Record.ItemsKeyed
  rw [hA, hCk, hRk, hRi]
  refine ⟨⟨?_, fun it hit => ?_⟩, fun it hit => ?_⟩
  · show ((r.vacTrees i M).allItems.map RItem.vacPair).Nodup
    rw [allItems_pairs_eq]
    refine List.nodup_flatMap.mpr ⟨fun f hf => ?_, List.pairwise_iff_getElem.mpr fun k l hk hl hkl => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have := (hcase k (by rw [← hlen]; exact hk)).2
      rw [gd k hk] at this
      exact ((faceReading_perm _).map _).nodup_iff.mp this
    · intro a ha hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
      have hk' : k < r.faces.length := by rw [← hlen]; exact hk
      have hl' : l < r.faces.length := by rw [← hlen]; exact hl
      have hx' := (hcase k hk').1 x (by rw [gd k hk]; exact (faceReading_mem_iff _ _).mpr hx)
      have hy' := (hcase l hl').1 y (by rw [gd l hl]; exact (faceReading_mem_iff _ _).mpr hy)
      have hkey : y.key = x.key := congrArg Prod.fst hxy
      have hside : y.side = x.side := congrArg Prod.snd hxy
      rcases hx' with ⟨hxo, hxa⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy' with ⟨hyo, hya⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [gd₀ k hk'] at hxo; rw [gd₀ l hl'] at hyo
        exact Nat.ne_of_lt hkl (vac_pair_face_eq hS.keyed hk' hl' hxo hyo hxy.symm)
      · exact hxa.1 (by rw [← hkey]; rfl)
      · exact hxa.1 (by rw [← hkey]; rfl)
      · exact hya.1 (by rw [hkey]; rfl)
      · exact Nat.ne_of_lt hkl rfl
      · simp [Record.vacNear, Record.vacFar] at hside
      · exact hya.1 (by rw [hkey]; rfl)
      · simp [Record.vacNear, Record.vacFar] at hside
      · exact Nat.ne_of_lt hkl rfl
  · obtain ⟨k, hk, hit'⟩ := mem_allItems_face hit
    rcases (hcase k (by rw [← hlen]; exact hk)).1 it hit' with ⟨ho, ha⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hmem : it ∈ r.allItems := vac_mem_allItems_of_face
        (by rw [List.getD_eq_getElem _ _ (by rw [← hlen]; exact hk)]; exact List.getElem_mem _) ho
      obtain ⟨h₁, h₂⟩ := hold it hmem
      exact ⟨fun hs' => kc _ (h₁ hs') ha.2, fun hs' => kr ▸ h₂ hs'⟩
    · exact ⟨fun _ => kq, fun h => by simp [Record.vacNear] at h⟩
    · exact ⟨fun _ => kq, fun h => by simp [Record.vacFar] at h⟩
  · obtain ⟨k, hk, hit'⟩ := mem_allItems_face hit
    rcases (hcase k (by rw [← hlen]; exact hk)).1 it hit' with ⟨ho, ha⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hmem : it ∈ r.allItems := vac_mem_allItems_of_face
        (by rw [List.getD_eq_getElem _ _ (by rw [← hlen]; exact hk)]; exact List.getElem_mem _) ho
      exact ki it (hS.itemsOfTrees it hmem) ha.2
    · exact kn
    · exact kf

end SymPlGH.Paper.Section14Record
