module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDisk

/-!
# The unshaded bigon on records: the trees after the vacuum step keep their invariants (Theorem 14.10)

The joined crossing replaces the tree `T` above the leaf `kb` (the bare leaf, or one crossing `κ` above it) by the
crossing `κQ` by `pQ`: the keys lose `κ` and gain the fresh key `κQ`, the items of the trees lose the sides of `κ` and
gain the sides of `κQ`, the leaves, the readout leaves and the stretches stay. So the trees after the vacuum step refer
to the program, their readouts fit, their keys are distinct, the vertex trees have leaves, and the faces keep their
darts and the numbers of their entries (`vacTrees_treeFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The tree at the root of `φ i` -/

theorem vacWrap_lists (o : Option RForest) (X : RTree) :
    (vacWrap o X).keys = X.keys ++ o.elim [] RForest.keys ∧
      (vacWrap o X).crossingKeys = X.crossingKeys ++ o.elim [] RForest.crossingKeys ∧
      (vacWrap o X).readoutKeys = X.readoutKeys ++ o.elim [] RForest.readoutKeys ∧
      (vacWrap o X).ritems = X.ritems ++ o.elim [] RForest.ritems ∧
      (vacWrap o X).leaves = X.leaves + o.elim 0 RForest.leaves := by
  cases o <;> simp [vacWrap, RTree.keys, RForest.keys, RTree.crossingKeys, RForest.crossingKeys, RTree.readoutKeys,
    RForest.readoutKeys, RTree.ritems, RForest.ritems, RTree.leaves, RForest.leaves]

theorem vacWrap_nodesBelow (o : Option RForest) (X : RTree) (b : ℕ) :
    (vacWrap o X).NodesBelow b ↔ X.NodesBelow b ∧ ∀ rest ∈ o, rest.NodesBelow b := by
  cases o <;> simp [vacWrap, RTree.NodesBelow, RForest.NodesBelow]

theorem vacWrap_fit (o : Option RForest) (X : RTree) (ws : WordProgram) :
    (vacWrap o X).ReadoutsFit ws ↔ X.ReadoutsFit ws ∧ ∀ rest ∈ o, RTree.ReadoutsFit ws (.equality rest) := by
  cases o with
  | none => simp [vacWrap]
  | some rest =>
    simp only [vacWrap, Option.mem_def, Option.some.injEq, forall_eq']
    exact Iff.rfl

/-- The tree above the leaf `kb`: its items are the sides of the crossing above the leaf, if any. -/
theorem vacT_facts {T : RTree} {kb : ℕ} (hT : T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) :
    T.ritems = ((T.crossAt kb).map fun x => (⟨x.1, some false, x.2.1⟩ : RItem)).toList ++
        ((T.crossAt kb).map fun x => (⟨x.1, some true, x.2.1⟩ : RItem)).toList ∧
      T.keys = ((T.crossAt kb).map Prod.fst).toList ∧ T.crossingKeys = ((T.crossAt kb).map Prod.fst).toList ∧
      T.readoutKeys = [] ∧ T.leaves = 1 := by
  rcases hT with rfl | ⟨κ, p, rfl⟩
  · simp [RTree.ritems, RTree.crossAt, RTree.keys, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves]
  · simp [RTree.ritems, RTree.crossAt, RTree.cornerName?, RTree.keys, RTree.crossingKeys, RTree.readoutKeys,
      RTree.leaves]

theorem vacTop_facts (κQ pQ kb : ℕ) :
    (vacTop κQ pQ kb).ritems = [⟨κQ, some false, pQ⟩, ⟨κQ, some true, pQ⟩] ∧ (vacTop κQ pQ kb).keys = [κQ] ∧
      (vacTop κQ pQ kb).crossingKeys = [κQ] ∧ (vacTop κQ pQ kb).readoutKeys = [] ∧ (vacTop κQ pQ kb).leaves = 1 := by
  simp [vacTop, RTree.ritems, RTree.keys, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves]

mutual
theorem RTree.vacInv_ritems_key_mem : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, hit => RForest.vacInv_ritems_key_mem cs it hit
  | .crossing key p _ c, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    simp only [RTree.keys, List.mem_cons]
    rcases hit with rfl | hit | rfl
    · exact Or.inl rfl
    · exact Or.inr (RTree.vacInv_ritems_key_mem c it hit)
    · exact Or.inl rfl
  | .readout key _ _ _, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit; subst hit; simp [RTree.keys]
  | .corner _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.vacInv_ritems_key_mem : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    simp only [RForest.keys, List.mem_append]
    rcases hit with hit | hit
    · exact Or.inl (RTree.vacInv_ritems_key_mem t it hit)
    · exact Or.inr (RForest.vacInv_ritems_key_mem rest it hit)
end

section Trees

variable {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The trees of the record and of `Record.vacTrees`**, split at the tree of `φ i`. -/
theorem vac_trees_lists (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    ∃ (L R : List RTree) (o : Option RForest) (T : RTree), r.trees = L ++ vacWrap o T :: R ∧
      (r.vacTrees i M).trees = L ++ vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb) :: R ∧
      (∀ rest ∈ o, kb ∉ rest.cornerNames) ∧ (T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) ∧
      r.vacCross i = T.crossAt kb := by
  obtain ⟨P, Q, o, T, h₀, h₁, -, -, -, ho, -, hT, hc⟩ := vac_trees_split C M
  refine ⟨P.map Prod.snd, Q.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd, o, T, ?_, ?_, ho, hT, hc⟩
  · simp [Record.trees, h₀]
  · have hs : (r.vacTrees i M).stretches = r.stretches := rfl
    simp [Record.trees, h₁, hs]

end Trees

/-! ## The entries start with the stretches -/

theorem zip_modify_pre {ds : List ℕ} {E : List (List RItem)} {j : ℕ} {g : List RItem → List RItem}
    {P : ℕ → List RItem → Prop} (h : ∀ a ∈ ds.zip E, P a.1 a.2)
    (hg : ∀ k (h₁ : k < ds.length) (h₂ : k < E.length), k = j → P ds[k] E[k] → P ds[k] (g E[k])) :
    ∀ a ∈ ds.zip (E.modify j g), P a.1 a.2 := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  have hk₁ : k < ds.length := by simp at hk; omega
  have hk₂ : k < E.length := by simp at hk; omega
  have hold := h (ds[k], E[k]) (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
  simp only [List.getElem_zip, List.getElem_modify]
  split
  · next he => exact hg k hk₁ hk₂ he.symm hold
  · exact hold

theorem prefix_insert {S l : List RItem} (h : S <+: l) (x : RItem) : S <+: l.take S.length ++ x :: l.drop S.length := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem nextIn_mem {l : List ℕ} {w : ℕ} (hw : w ∈ l) : nextIn l w ∈ l := by
  unfold nextIn
  have hpos : 0 < l.length := List.length_pos_of_mem hw
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

theorem vac_mem_of_lookup {β : Type} : ∀ {l : List (ℕ × β)} {d : ℕ} {v : β}, l.lookup d = some v → (d, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, d, v, h => by
    simp only [List.lookup] at h
    split at h
    · next he => simp only [Option.some.injEq] at h; subst h; simp at he; subst he; simp
    · exact List.mem_cons_of_mem _ (vac_mem_of_lookup h)

section Entries

variable {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- The items of the stretches have no key of a vertex tree. -/
theorem stretchItems_key_ne (hk : (r.rtrees.flatMap RTree.keys).Nodup) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees)
    {κ : ℕ} (hκ : κ ∈ w.2.keys) (d : ℕ) : ∀ it ∈ r.stretchItems d, it.key ≠ κ := by
  intro it hit he
  unfold Record.stretchItems at hit
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp hit
  have htm : t.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    cases hl : r.stretches.lookup d with
    | none => rw [hl] at ht; simp at ht
    | some l =>
      rw [hl] at ht
      exact List.mem_flatMap.mpr ⟨(d, l), vac_mem_of_lookup hl, List.mem_map_of_mem ht⟩
  have h₁ := (List.nodup_append.mp (by simpa [Record.rtrees, List.flatMap_append] using hk)).2.2
  exact h₁ κ (List.mem_flatMap.mpr ⟨w.2, List.mem_map_of_mem hw, hκ⟩) κ
    (List.mem_flatMap.mpr ⟨t.2, htm, he ▸ RTree.vacInv_ritems_key_mem t.2 it hit'⟩) rfl

/-- **The entries after the joined crossing start with the stretches.** -/
theorem vacTrees_entriesStart (C : VacCtx K letters r i kb kz ps) (M : Letter) : (r.vacTrees i M).EntriesStart := by
  have hS := C.stage
  have hst : ∀ d, (r.vacTrees i M).stretchItems d = r.stretchItems d := fun d => rfl
  have hgr : (r.vacTrees i M).graph = r.graph := rfl
  rcases Option.eq_none_or_eq_some (r.vacCross i) with hc | ⟨⟨κ, p, inv⟩, hc⟩
  · have hfaces : (r.vacTrees i M).faces =
        r.faces.map (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i))) := by
      simp only [Record.vacTrees, hc]
    intro f hf a ha
    rw [hfaces] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [hst, hgr]
    have hg₀ := hS.entriesStart g hg
    revert a
    unfold vacInsert
    dsimp only
    have step₁ : ∀ a ∈ (if r.graph.vacPhi i ∈ g.1 then (g.1, g.2.1.modify (g.1.idxOf (r.graph.vacPhi i))
        (· ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]), g.2.2) else g).1.zip
        (if r.graph.vacPhi i ∈ g.1 then (g.1, g.2.1.modify (g.1.idxOf (r.graph.vacPhi i))
        (· ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]), g.2.2) else g).2.1,
        r.stretchItems (r.graph.right.getD a.1 0) <+: a.2 := by
      split
      · exact zip_modify_pre (P := fun d l => r.stretchItems (r.graph.right.getD d 0) <+: l) hg₀
          fun k _ _ _ h => List.IsPrefix.trans h (List.prefix_append _ _)
      · exact hg₀
    generalize (if r.graph.vacPhi i ∈ g.1 then (g.1, g.2.1.modify (g.1.idxOf (r.graph.vacPhi i))
        (· ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩]), g.2.2) else g) = f₁ at step₁ ⊢
    split
    · next hvb =>
      dsimp only
      refine zip_modify_pre (P := fun d l => r.stretchItems (r.graph.right.getD d 0) <+: l) step₁
        fun k h₁ h₂ hk h => ?_
      have hw := nextIn_mem hvb
      have e : _ = nextIn _ (r.graph.vacBeyond i) := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
      simp only [hk] at h ⊢
      rw [e] at h ⊢
      exact prefix_insert h _
    · exact step₁
  · obtain ⟨-, hκr⟩ := vacCross_key C hc
    have hfaces : (r.vacTrees i M).faces = r.faces.map fun f =>
        (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2) := by
      simp only [Record.vacTrees, hc]
    have hwm : (r.graph.vacPhi i, r.wbTreeAt (r.graph.vacPhi i)) ∈ r.vertexTrees := by
      obtain ⟨w, hw, hw1⟩ := List.mem_map.mp C.root
      rw [← hw1, Record.wbTreeAt_eq C.roots hw]; exact hw
    have hκk : κ ∈ (r.wbTreeAt (r.graph.vacPhi i)).keys := keys_of_crossAt (x := (κ, p, inv)) hc
    have hne := stretchItems_key_ne hS.keysNodup hwm hκk
    intro f hf a ha
    rw [hfaces] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [hst, hgr]
    rw [List.zip_map_right] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have h := (hS.entriesStart g hg b hb).map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))
    have e : (r.stretchItems (r.graph.right.getD b.1 0)).map
        (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))) = r.stretchItems (r.graph.right.getD b.1 0) :=
      (List.map_congr_left fun it hit => by simp [RItem.vacRename, hne _ it hit]).trans (List.map_id _)
    rw [e] at h
    exact h

end Entries

/-! ## The fields of the trees -/

theorem flatMap_eq_of_map {α β : Type} {l l' : List α} {g : α → List β} (h : l.map g = l'.map g) :
    l.flatMap g = l'.flatMap g := by
  have e : ∀ m : List α, m.flatMap g = (m.map g).flatten := fun m => by induction m <;> simp_all
  rw [e, e, h]

section Fields

variable {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem vacTrees_faces_shape (r : Record) (i : ℕ) (M : Letter) :
    (r.vacTrees i M).faces.map (fun f => (f.1, f.2.1.length, f.2.2)) = r.faces.map (fun f => (f.1, f.2.1.length, f.2.2)) := by
  unfold Record.vacTrees
  split
  · simp
  · simp only [List.map_map]
    exact List.map_congr_left fun f _ => by
      obtain ⟨h₁, h₂, h₃⟩ := vacInsert_parts r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f
      simp [h₁, h₂, h₃]

/-- **The tree facts after the vacuum step**, for any record with the trees and entries of `Record.vacTrees` that
extends it. -/
theorem vacInv_treeFields (C : VacCtx K letters r i kb kz ps) (M : Letter) {r' : Record}
    (hs : VacSame (r.vacTrees i M) r') (hext : (r.vacTrees i M).Extends r') :
    (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧ (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ (∀ v ∈ r'.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil) ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      (∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) := by
  have hS := C.stage
  have tr : r'.trees = (r.vacTrees i M).trees := by simp only [Record.trees, hs.vertexTrees, hs.stretches]
  have hst : r'.stretches = r.stretches := hs.stretches
  have hgr : r'.graph = r.graph := hs.graph
  obtain ⟨L, R, o, T, h₀, h₁, ho, hT, hc⟩ := vac_trees_lists C M
  have hext' : r.Extends r' := (vacTrees_extends r i M).vacTrans hext
  obtain ⟨more, hmore⟩ := hext'.program
  have hle : r.program.length ≤ r'.program.length := hext'.programLength_le
  have hpQ : vacNode r.program.length (r.vacCross i) < r'.program.length :=
    lt_of_lt_of_le (by rw [vacTrees_program, List.length_append]; exact vacNode_lt _ M _) hext.programLength_le
  have hmemOld : ∀ t, t ∈ L ∨ t ∈ R → t ∈ r.trees := fun t ht => by
    rw [h₀]; rcases ht with ht | ht
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  have hX : vacWrap o T ∈ r.trees := by rw [h₀]; simp
  have cases' : ∀ t ∈ r'.trees, t ∈ L ∨ t ∈ R ∨ t = vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb) := by
    intro t ht; rw [tr, h₁] at ht
    rcases List.mem_append.mp ht with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hbelow : ∀ t ∈ r'.trees, t.NodesBelow r'.program.length := by
    intro t ht
    rcases cases' t ht with h | h | rfl
    · exact RTree.nodesBelow_mono hle t (hS.treesBelow t (hmemOld t (Or.inl h)))
    · exact RTree.nodesBelow_mono hle t (hS.treesBelow t (hmemOld t (Or.inr h)))
    · have hx := (vacWrap_nodesBelow o T _).mp (hS.treesBelow _ hX)
      refine (vacWrap_nodesBelow o _ _).mpr ⟨⟨hpQ, trivial⟩, fun rest hr => ?_⟩
      exact RForest.nodesBelow_mono hle rest (hx.2 rest hr)
  refine ⟨hbelow, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmore]
    rcases cases' t ht with h | h | rfl
    · exact RTree.readoutsFit_append _ _ hS.backward t (hS.treesBelow t (hmemOld t (Or.inl h))) (hS.fit t (hmemOld t (Or.inl h)))
    · exact RTree.readoutsFit_append _ _ hS.backward t (hS.treesBelow t (hmemOld t (Or.inr h))) (hS.fit t (hmemOld t (Or.inr h)))
    · have hx := (vacWrap_fit o T _).mp (hS.fit _ hX)
      have hb := (vacWrap_nodesBelow o T _).mp (hS.treesBelow _ hX)
      refine (vacWrap_fit o _ _).mpr ⟨trivial, fun rest hr => ?_⟩
      exact RTree.readoutsFit_append _ _ hS.backward (.equality rest) (hb.2 rest hr) (hx.2 rest hr)
  · have hk := hS.keysNodup
    rw [Record.vac_rtrees_eq_trees, h₀] at hk
    rw [Record.vac_rtrees_eq_trees, tr, h₁]
    obtain ⟨k₁, -, -, -, -⟩ := vacWrap_lists o T
    obtain ⟨k₂, -, -, -, -⟩ := vacWrap_lists o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)
    obtain ⟨-, tk, -, -, -⟩ := vacT_facts hT
    obtain ⟨-, qk, -, -, -⟩ := vacTop_facts r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb
    simp only [List.flatMap_append, List.flatMap_cons, k₁, k₂, tk, qk] at hk ⊢
    have hsub : List.Sublist (L.flatMap RTree.keys ++ (o.elim [] RForest.keys ++ R.flatMap RTree.keys))
        (L.flatMap RTree.keys ++ ((((T.crossAt kb).map Prod.fst).toList ++ o.elim [] RForest.keys) ++ R.flatMap RTree.keys)) := by
      refine List.Sublist.append_left ?_ _
      rw [List.append_assoc]
      exact List.sublist_append_right _ _
    have hfresh : r.vacFreshKey ∉ L.flatMap RTree.keys ++ (o.elim [] RForest.keys ++ R.flatMap RTree.keys) := by
      intro hm
      have hm' := hsub.subset hm
      have : r.vacFreshKey ∈ r.rtrees.flatMap RTree.keys := by
        rw [Record.vac_rtrees_eq_trees, h₀]
        simpa [List.flatMap_append, List.flatMap_cons, k₁, tk] using hm'
      exact Nat.lt_irrefl _ (Record.key_lt_vacFreshKey this)
    have hperm : (L.flatMap RTree.keys ++ (([r.vacFreshKey] ++ o.elim [] RForest.keys) ++ R.flatMap RTree.keys)).Perm
        (r.vacFreshKey :: (L.flatMap RTree.keys ++ (o.elim [] RForest.keys ++ R.flatMap RTree.keys))) := by
      simp only [List.cons_append]
      exact List.perm_middle
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh, hsub.nodup hk⟩)
  · intro v hv
    obtain ⟨P, Q, o', T', g₀, g₁, -, -, -⟩ := vac_trees_split C M
    rw [hs.vertexTrees, g₁] at hv
    rcases List.mem_append.mp hv with h | h
    · exact hS.vertexLeaves v (by rw [g₀]; exact List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · left
        obtain ⟨-, -, -, -, hl⟩ := vacWrap_lists o' (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)
        obtain ⟨-, -, -, -, hl'⟩ := vacTop_facts r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb
        simp only [hl, hl']; omega
      · exact hS.vertexLeaves v (by rw [g₀]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · rw [hst, hgr]; exact ⟨hS.stretchesKeyed.1, hS.stretchesKeyed.2⟩
  · rw [hst, hgr]; exact hS.stretchesShaded
  · have hsh : r'.faces.map (fun f => (f.1, f.2.1.length)) = r.faces.map (fun f => (f.1, f.2.1.length)) := by
      have h₁ := congrArg (List.map fun x : List ℕ × List (List RItem) => (x.1, x.2.length)) hs.faces
      have h₂ := congrArg (List.map fun x : List ℕ × ℕ × ℕ => (x.1, x.2.1)) (vacTrees_faces_shape r i M)
      simp only [List.map_map] at h₁ h₂
      exact h₁.trans h₂
    have hfst : r'.faces.map Prod.fst = r.faces.map Prod.fst := by
      have := congrArg (List.map Prod.fst) hsh
      simp only [List.map_map] at this
      exact this
    refine ⟨by rw [flatMap_eq_of_map hfst]; exact hS.facesNodup.1, fun f hf j hj => ?_, fun f hf => ?_⟩
    · have : f.1 ∈ r.faces.map Prod.fst := by rw [← hfst]; exact List.mem_map_of_mem hf
      obtain ⟨g, hg, he⟩ := List.mem_map.mp this
      rw [hgr]; exact hS.facesNodup.2.1 g hg j (he ▸ hj)
    · have : (f.1, f.2.1.length) ∈ r.faces.map (fun f => (f.1, f.2.1.length)) := by
        rw [← hsh]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
      obtain ⟨g, hg, he⟩ := List.mem_map.mp this
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2]; exact hS.facesNodup.2.2 g hg

end Fields

end SymPlGH.Paper.Section14Record
