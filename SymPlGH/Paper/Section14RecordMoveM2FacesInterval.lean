module

public import SymPlGH.Paper.Section14RecordMoveM2FacesTrees
public import SymPlGH.Paper.Section14RecordMoveM2FacesPos
public import SymPlGH.Paper.Section14RecordMoveM2FacesContour
public import SymPlGH.Paper.Section14RecordMoveM2FacesPath

/-!
# Where the moved interval is read (Lemma 14.8)

The moved interval of the contraction at `z` (the stretch of `b = R z`, the tree of `z`, the stretch of `c = L z`) is
read in the white face of `z`, in the entries of `z` and of `rc = R c` (`M2Run.interval_located`): the stretches
open the entries of their darts, and the tree of `z` reads the contents of the white corner of `z`, which the entry
of `z` reads after the stretch of `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

theorem itemLegs_entry (dc : Deco Dt) (w w' : Dt) :
    itemLegs (dc.entry w w') = dc.fringeLegs (dc.right w) ++ itemLegs (dc.seg (dc.right w')) := by
  simp only [Deco.entry, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]

/-- **The white face of the contracted vertex**: the face of the record holding `z` and `rc`, with the entries of
`z` and of `rc` read through the state. -/
theorem M2Run.zFace (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ f ∈ r.faces, r.m2z d ∈ f.1 ∧ r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 ∧
      readingLegs r.program nm (faceItems f (r.m2z d)) =
        st.deco.fringeLegs (st.S.right R.x₀) ++ itemLegs (st.seg (st.S.left R.x₀)) ∧
      readingLegs r.program nm (faceItems f (r.graph.R (r.graph.L (r.m2z d)))) =
        st.deco.fringeLegs (st.S.left R.x₀) ++
          itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ (st.S.right (st.S.left R.x₀))))) := by
  have hwx : st.C.faceColour R.x₀ = false := by
    have h1 := R.black
    have h2 := st.C.colour_at_next_vertex R.x₀
    unfold OState.black at h1
    have h3 : (!st.C.faceColour R.x₀) = true := h2.symm.trans h1
    simpa using h3
  obtain ⟨f, hf, hz⟩ := R.white_mem_face hu hwx
  obtain ⟨ds, Rm, rd, hm, hc, -⟩ := R.face_matched hu hf
  have walks := M2At.face_walks st.C R.move
  set rc := st.S.right (st.S.left R.x₀) with hrc
  have hinv : (facePerm st.S)⁻¹ R.x₀ = rc := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact walks.2.2.1.symm
  have hxds : R.x₀ ∈ ds := by
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate]; exact (mem_dartsOf R.e).mpr hz
  have hrcds : rc ∈ ds := hinv ▸ hc.inv_apply_mem hxds
  have hrcf : (R.e rc).val ∈ f.1 := by
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate] at hrcds; exact (mem_dartsOf R.e).mp hrcds
  have hzv : (R.e R.x₀).val = r.m2z d := R.hx
  have hrcv : (R.e rc).val = r.graph.R (r.graph.L (r.m2z d)) := by
    rw [hrc, R.hR, R.hL, hzv]; rfl
  have e₁ := R.old_entry hu hI hf hz
  have e₂ := R.old_entry hu hI hf hrcf
  rw [hinv] at e₁
  have l₁ := congrArg itemLegs e₁
  have l₂ := congrArg itemLegs e₂
  rw [itemLegs_map_inl, itemLegs_entry] at l₁ l₂
  refine ⟨f, hf, hzv ▸ hz, hrcv ▸ hrcf, ?_, ?_⟩
  · rw [← hzv, ← l₁]
    show st.deco.fringeLegs (st.S.right R.x₀) ++ itemLegs (st.seg (st.S.right rc)) = _
    rw [hrc, st.C.pairInvolutive (st.S.left R.x₀)]
  · rw [← hrcv, ← l₂]
    show st.deco.fringeLegs (st.S.right rc) ++ itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ rc))) = _
    rw [hrc, st.C.pairInvolutive (st.S.left R.x₀)]

/-- An item at a dart of a face is an item of the readings. -/
theorem mem_allItems {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length) {it : RItem} (hit : it ∈ faceItems f i) :
    it ∈ r.allItems := by
  refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨faceItems f i, ?_, hit⟩⟩
  rw [face_entries_eq f hnd hlen]
  exact List.mem_map_of_mem hi

/-- The entry of a dart of a face starts with the items of the stretch on its edge. -/
theorem entry_starts {r : Record} (hS : r.EntriesStart) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {i : ℕ} (hi : i ∈ f.1) (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length) :
    r.stretchItems (r.graph.R i) <+: faceItems f i := by
  refine hS f hf (i, faceItems f i) ?_
  rw [face_entries_eq f hnd hlen]
  exact mem_zip_map_self _ hi
where
  mem_zip_map_self {β : Type} (g : ℕ → β) : ∀ {l : List ℕ} {i : ℕ}, i ∈ l → (i, g i) ∈ l.zip (l.map g)
    | [], _, h => absurd h List.not_mem_nil
    | j :: l, i, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_zip_map_self g h)

/-- The items of a stretch. -/
theorem stretchItems_eq (r : Record) (i : ℕ) : r.stretchItems i = intervalItems (r.stretchOf i) := rfl

/-- The trees of the stretches are trees of the record. -/
theorem stretchOf_mem_rtrees (r : Record) (i : ℕ) : ∀ g ∈ r.stretchOf i, g.2 ∈ r.rtrees := by
  intro g hg
  unfold Record.stretchOf at hg
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, l), mem_of_lookup hl, List.mem_map_of_mem hg⟩)

/-- **An item of the trees with a key of a list of trees of the record is an item of one of them.** -/
theorem mem_intervalItems_of_key {r : Record} (hK : (r.rtrees.flatMap RTree.keys).Nodup)
    {fs : List (Bool × RTree)} (hfs : ∀ g ∈ fs, g.2 ∈ r.rtrees) {it : RItem} (hit : it ∈ r.treeItems)
    (hk : it.key ∈ intervalKeys fs) : it ∈ intervalItems fs := by
  obtain ⟨t', ht', hit'⟩ := List.mem_flatMap.mp hit
  obtain ⟨g, hg, hkg⟩ := List.mem_flatMap.mp hk
  have hk' := RTree.key_mem_of_ritems_path t' it hit'
  rcases disjoint_of_flatMap_nodup RTree.keys hK ht' (hfs g hg) it.key hk' hkg with h | h
  · exact List.mem_flatMap.mpr ⟨g, hg, h ▸ hit'⟩
  · exact h.elim

/-- **The tree of `z` is read in the entry of `z`.** -/
theorem M2Run.tz_at_z (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hz : r.m2z d ∈ f.1)
    (hlegs : readingLegs r.program nm (faceItems f (r.m2z d)) =
      st.deco.fringeLegs (st.S.right R.x₀) ++ itemLegs (st.seg (st.S.left R.x₀))) :
    ∀ g ∈ (r.treeAt (r.m2z d)).2.ritems, g ∈ faceItems f (r.m2z d) := by
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts hu hI hD
  obtain ⟨v, hv, hxv, hmem, -, hM⟩ := R.treeAt_spec hu R.x₀
  rw [R.hx] at hmem hM
  obtain ⟨hroot, hds⟩ := R.z_record hu hv hxv
  have hwl : st.black (st.S.left R.x₀) = false := by rw [black_left, R.black]; rfl
  -- the legs of the tree of `z` are read in the white corner of `z`
  have hsub : ∀ n ∈ ((r.treeAt (r.m2z d)).2.toCTree r.program nm).legs, n ∈ itemLegs (st.seg (st.S.left R.x₀)) := by
    intro n hn
    rw [CTree.legs_eq_items, ← hM.1.1, hu.items v hv] at hn
    obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn
    obtain ⟨its, hits, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hits
    rw [hds y hy] at hx
    simp only [OState.cornerItems, hwl, Bool.false_eq_true, ↓reduceIte] at hx
    exact List.mem_filterMap.mpr ⟨x, hx, hxn⟩
  have htz : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hmem)
  have hfit := hI.fit _ htz
  intro g hg
  have hgT : g ∈ r.treeItems := List.mem_flatMap.mpr ⟨_, htz, hg⟩
  have hh := head_legs_ne r.program nm g (hTw g hgT).2
  have hn : nm g.key g.sideCode 0 ∈ g.legs r.program nm := List.mem_of_head? hh
  have hn' : nm g.key g.sideCode 0 ∈ readingLegs r.program nm (faceItems f (r.m2z d)) := by
    rw [hlegs]
    refine List.mem_append_right _ (hsub _ ?_)
    rw [← RTree.readingLegs_ritems_fit r.program nm _ hfit]
    exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  obtain ⟨f', hf', hnf'⟩ := List.mem_flatMap.mp hn'
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hf'T : f' ∈ r.treeItems :=
    hI.itemsOfTrees f' (mem_allItems hf hz ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf) hf')
  rw [← mem_of_leg r.program nm hTnd hTL hf'T hgT hnf' hn]
  exact hf'

/-- The keys and sides of the items of one entry are distinct. -/
theorem entry_keys_nodup {r : Record} (hK : (r.allItems.map fun i => (i.key, i.side)).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) (hnd : f.1.Nodup)
    (hlen : f.2.1.length = f.1.length) : ((faceItems f i).map fun it => (it.key, it.side)).Nodup := by
  refine hK.sublist (List.Sublist.map _ ?_)
  have h₁ : faceItems f i ∈ f.2.1 := by
    rw [face_entries_eq f hnd hlen]; exact List.mem_map_of_mem hi
  refine (List.sublist_flatten_of_mem h₁).trans ?_
  unfold Record.allItems
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) hf)

/-- **The moved interval is read only where the contraction removes it** (Lemma 14.8): no item of a surviving entry,
nor of the entry of `rc` after the stretch of `c`, has a key of the moved interval or is one of its items. -/
theorem M2IntervalItemsAt (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    (∀ i ∈ f.1, r.graph.m2Keep (r.m2z d) i = true → ∀ it ∈ faceItems f i,
      it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) ∧ it ∉ intervalItems (r.m2Interval (r.m2z d))) ∧
    (r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 → ∀ it ∈ (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop
        (r.stretchItems (r.graph.L (r.m2z d))).length,
      it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) ∧ it ∉ intervalItems (r.m2Interval (r.m2z d))) := by
  obtain ⟨W, hW, hzW, hrcW, lz, -⟩ := R.zFace hu hI
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hnd : ∀ g ∈ r.faces, g.1.Nodup := fun g hg => (List.nodup_flatMap.mp hN).1 g hg
  have hK := hI.keyed.1
  -- the record reads the rotation and pairing of the state
  have hRR : r.graph.R (r.graph.R (r.graph.L (r.m2z d))) = r.graph.L (r.m2z d) := by
    have e₁ : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by rw [R.hL, R.hx]; rfl
    have e₂ : ∀ y, r.graph.R (R.e y).val = (R.e (st.S.right y)).val := fun y => (R.hR y).symm
    rw [e₁, e₂, e₂, st.C.pairInvolutive]
  -- the interval is read in the entries of `z` and of `rc`
  have hloc : ∀ g ∈ intervalItems (r.m2Interval (r.m2z d)), g ∈ faceItems W (r.m2z d) ∨
      g ∈ (faceItems W (r.graph.R (r.graph.L (r.m2z d)))).take (r.stretchItems (r.graph.L (r.m2z d))).length := by
    intro g hg
    unfold Record.m2Interval intervalItems at hg
    simp only [List.flatMap_append, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact Or.inl ((entry_starts hI.entriesStart hW hzW (hnd W hW) (hlen W hW)).subset hg)
    · split_ifs at hg
      · simp at hg
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hg
        exact Or.inl (R.tz_at_z hu hI hD hW hzW lz g hg)
    · right
      have hp := entry_starts hI.entriesStart hW hrcW (hnd W hW) (hlen W hW)
      rw [hRR] at hp
      rw [← List.prefix_iff_eq_take.mp hp]
      exact hg
  -- the trees of the interval are trees of the record
  have hfs : ∀ g ∈ r.m2Interval (r.m2z d), g.2 ∈ r.rtrees := by
    intro g hg
    unfold Record.m2Interval at hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact stretchOf_mem_rtrees r _ g hg
    · split_ifs at hg
      · simp at hg
      simp only [List.mem_singleton] at hg
      subst hg
      obtain ⟨v, -, -, hmem, -⟩ := R.treeAt_spec hu R.x₀
      rw [R.hx] at hmem
      exact List.mem_append_left _ (List.mem_map_of_mem hmem)
    · exact stretchOf_mem_rtrees r _ g hg
  have hkey : ∀ {it : RItem}, it ∈ r.allItems → it ∉ intervalItems (r.m2Interval (r.m2z d)) →
      it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) := fun hit hn hk =>
    hn (mem_intervalItems_of_key hI.keysNodup hfs (hI.itemsOfTrees _ hit) hk)
  -- `z` and `rc` are distinct darts
  have hzrc : r.m2z d ≠ r.graph.R (r.graph.L (r.m2z d)) := by
    intro h
    have e₁ : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
      rw [R.hR, R.hL, R.hx]; rfl
    have h2 : (R.e R.x₀).val = (R.e (st.S.right (st.S.left R.x₀))).val := R.hx.trans (h.trans e₁)
    have h' := R.e.injective (Fin.ext h2)
    have s₁ := st.C.shoreAcrossEdge (st.S.left R.x₀)
    have s₂ := st.C.shoreAtVertex R.x₀
    rw [← h', s₂] at s₁
    cases hs : st.C.shore R.x₀ <;> simp [hs] at s₁
  constructor
  · intro i hi hk it hit
    have hall := mem_allItems hf hi (hnd f hf) (hlen f hf) hit
    have hn : it ∉ intervalItems (r.m2Interval (r.m2z d)) := by
      intro hin
      have hkz : r.graph.m2Keep (r.m2z d) (r.m2z d) = false := by simp [DartCode.m2Keep]
      have hkrc : r.graph.m2Keep (r.m2z d) (r.graph.R (r.graph.L (r.m2z d))) = false := by
        simp [DartCode.m2Keep]
      rcases hloc it hin with h | h
      · have := item_pos_unique r hK hN hlen hf hW hi hzW hit h rfl
        rw [this, hkz] at hk; cases hk
      · have := item_pos_unique r hK hN hlen hf hW hi hrcW hit (List.mem_of_mem_take h) rfl
        rw [this, hkrc] at hk; cases hk
    exact ⟨hkey hall hn, hn⟩
  · intro hrc it hit
    have hit' := List.mem_of_mem_drop hit
    have hall := mem_allItems hf hrc (hnd f hf) (hlen f hf) hit'
    have hn : it ∉ intervalItems (r.m2Interval (r.m2z d)) := by
      intro hin
      rcases hloc it hin with h | h
      · exact hzrc (item_pos_unique r hK hN hlen hW hf hzW hrc h hit' rfl)
      · -- the face of `rc` is `W`, and the item is read twice in its entry
        have hfW : f = W := by
          rcases disjoint_of_flatMap_nodup Prod.fst hN hf hW _ hrc hrcW with h | h
          · exact h
          · exact h.elim
        subst hfW
        have hnd' := entry_keys_nodup hK hf hrc (hnd f hf) (hlen f hf)
        rw [← List.take_append_drop (r.stretchItems (r.graph.L (r.m2z d))).length
          (faceItems f (r.graph.R (r.graph.L (r.m2z d)))), List.map_append] at hnd'
        exact (List.nodup_append.mp hnd').2.2 _ (List.mem_map_of_mem h) _ (List.mem_map_of_mem hit) rfl
    exact ⟨hkey hall hn, hn⟩

end SymPlGH.Paper.Section14Record
