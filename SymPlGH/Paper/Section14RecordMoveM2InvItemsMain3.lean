module

public import SymPlGH.Paper.Section14RecordMoveM2InvItemsMain2

/-!
# The items after the contraction are distinct: the conclusion (proof of Lemma 14.23)

`m2Pre_count_le`: before the steps every key and side is counted at most once, the moved interval being apart from
the old items of the surviving darts (`hloc`). The steps of the normal form of the merged tree (`hsteps`: none, a
merge or an absorption with the fresh key) keep the items distinct (`fuse_merge_nodup`, `fuse_absorb_nodup`), so the
items after the move are distinct (`m2Core_items_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## The steps keep items distinct -/

theorem nodup_filterMap_ks (φ : RItem → Option RItem) : ∀ (l : List RItem), (l.map RItem.kside).Nodup →
    (∀ a ∈ l, ∀ b ∈ l, ∀ a' b', φ a = some a' → φ b = some b' → a'.kside = b'.kside → a.kside = b.kside) →
    ((l.filterMap φ).map RItem.kside).Nodup
  | [], _, _ => by simp
  | x :: l, h, hφ => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := nodup_filterMap_ks φ l h.2 fun a ha b hb => hφ a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)
    rw [List.filterMap_cons]
    cases hx : φ x with
    | none => exact ih
    | some x' =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨y', hy', e⟩ := List.mem_map.mp hm
      obtain ⟨y, hy, hφy⟩ := List.mem_filterMap.mp hy'
      exact h.1 (List.mem_map.mpr ⟨y, hy, (hφ x List.mem_cons_self y (List.mem_cons_of_mem _ hy) x' y' hx hφy
        e.symm).symm⟩)

theorem merge_cases {key k₁ k₂ P : ℕ} {a a' : RItem}
    (h : (if a.key = k₁ ∧ a.side.isSome then some (⟨key, a.side, P⟩ : RItem)
      else if a.key = k₂ ∧ a.side.isSome then none else some a) = some a') :
    (a.key = k₁ ∧ a' = ⟨key, a.side, P⟩) ∨ a' = a := by
  by_cases c₁ : a.key = k₁ ∧ a.side.isSome
  · rw [if_pos c₁] at h; exact Or.inl ⟨c₁.1, (Option.some.inj h).symm⟩
  · rw [if_neg c₁] at h
    by_cases c₂ : a.key = k₂ ∧ a.side.isSome
    · rw [if_pos c₂] at h; cases h
    · rw [if_neg c₂] at h; exact Or.inr (Option.some.inj h).symm

/-- **A merge with a fresh key keeps the items distinct.** -/
theorem fuse_merge_nodup {key k₁ k₂ n₁ n₂ P : ℕ} {l : List RItem} (h : (l.map RItem.kside).Nodup)
    (hfresh : ∀ it ∈ l, it.key ≠ key) :
    (((NormStep.merge key k₁ k₂ n₁ n₂ P).fuse l).map RItem.kside).Nodup := by
  refine nodup_filterMap_ks _ l h fun a ha b hb a' b' h₁ h₂ e => ?_
  rcases merge_cases h₁ with ⟨c₁, e₁⟩ | e₁ <;> rcases merge_cases h₂ with ⟨c₂, e₂⟩ | e₂ <;>
    rw [e₁, e₂] at e <;> simp only [RItem.kside, Prod.mk.injEq] at e ⊢
  · exact ⟨c₁.trans c₂.symm, e.2⟩
  · exact absurd e.1.symm (hfresh b hb)
  · exact absurd e.1 (hfresh a ha)
  · exact e

theorem absorb_cases {key kc kr P : ℕ} {a a' : RItem}
    (h : (if a.key = kc ∧ a.side = some false then some (⟨key, none, P⟩ : RItem)
      else if (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none) then none else some a) = some a') :
    (a.key = kc ∧ a.side = some false ∧ a' = ⟨key, none, P⟩) ∨ a' = a := by
  by_cases c₁ : a.key = kc ∧ a.side = some false
  · rw [if_pos c₁] at h; exact Or.inl ⟨c₁.1, c₁.2, (Option.some.inj h).symm⟩
  · rw [if_neg c₁] at h
    by_cases c₂ : (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)
    · rw [if_pos c₂] at h; cases h
    · rw [if_neg c₂] at h; exact Or.inr (Option.some.inj h).symm

/-- **An absorption with a fresh key keeps the items distinct.** -/
theorem fuse_absorb_nodup {key kc kr n m P : ℕ} {l : List RItem} (h : (l.map RItem.kside).Nodup)
    (hfresh : ∀ it ∈ l, it.key ≠ key) :
    (((NormStep.absorb key kc kr n m P).fuse l).map RItem.kside).Nodup := by
  refine nodup_filterMap_ks _ l h fun a ha b hb a' b' h₁ h₂ e => ?_
  rcases absorb_cases h₁ with ⟨c₁, s₁, e₁⟩ | e₁ <;> rcases absorb_cases h₂ with ⟨c₂, s₂, e₂⟩ | e₂ <;>
    rw [e₁, e₂] at e <;> simp only [RItem.kside, Prod.mk.injEq] at e ⊢
  · exact ⟨c₁.trans c₂.symm, s₁.trans s₂.symm⟩
  · exact absurd e.1.symm (hfresh b hb)
  · exact absurd e.1 (hfresh a ha)
  · exact e

/-! ## The entries before the steps -/

/-- The items of one entry after the contraction. -/
theorem mem_m2Entry {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y i : ℕ} {it : RItem}
    (h : it ∈ m2Entry old Lb rc ra na nc moved K₀ Y i) :
    it ∈ old i ∨ (i = Lb ∧ (it = ⟨K₀, some true, Y⟩ ∨ it ∈ (old rc).drop nc)) ∨
      (i = ra ∧ (it ∈ moved ∨ it = ⟨K₀, some false, Y⟩)) := by
  unfold m2Entry at h
  dsimp only at h
  have hb : ∀ {x}, x ∈ (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i) →
      x ∈ old i ∨ (i = Lb ∧ (x = ⟨K₀, some true, Y⟩ ∨ x ∈ (old rc).drop nc)) := by
    intro x hx
    split at hx
    · rename_i e; subst e
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr ⟨rfl, Or.inl hx⟩
      · exact Or.inr ⟨rfl, Or.inr hx⟩
    · exact Or.inl hx
  split at h
  · rename_i e
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with ((h | h) | h) | h
    · rcases hb (List.mem_of_mem_take h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨e, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨e, Or.inr h⟩)
    · rcases hb (List.mem_of_mem_drop h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  · rcases hb h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

/-- **The items before the steps**: old items of the surviving darts re-labelled, the moved interval, or the two sides
of the new crossing. -/
theorem mem_m2Pre {it : RItem} (h : it ∈ r.m2Pre d) :
    it ∈ (r.m2OldKept d).map (r.m2RelabItem d) ∨ it ∈ intervalItems (r.m2Fz d) ∨
      it = ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ ∨ it = ⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ := by
  unfold Record.m2Pre at h
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  have hO : ∀ x ∈ (f.1.filter (r.graph.m2Keep (r.m2z d))).flatMap (faceItems f) ++
      (if r.graph.L (r.graph.R (r.m2z d)) ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) then
        (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length else []),
      r.m2RelabItem d x ∈ (r.m2OldKept d).map (r.m2RelabItem d) := fun x hx =>
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨f, hf, hx⟩)
  rcases mem_m2Entry h with h | ⟨e, h | h⟩ | ⟨e, h | h⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact Or.inl (hO x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, hx⟩)))
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [← List.map_drop] at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    refine Or.inl (hO x (List.mem_append_right _ ?_))
    rw [if_pos (e ▸ hi)]; exact hx
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The items after the contraction are distinct -/

theorem stub_nodup {key p : ℕ} {inv : Bool} {l : List RItem} (h : (l.map RItem.kside).Nodup) :
    (((NormStep.stub key p inv).fuse l).map RItem.kside).Nodup :=
  h.sublist ((List.filter_sublist).map _)

/-- **The entries before the steps are distinct**, the items of the surviving darts having no key of the moved
interval (`hloc`). -/
theorem m2Pre_nodup (hI : RunInvCore K r)
    (hloc : ∀ it ∈ r.m2OldKept d, it.key ∉ intervalKeys (r.m2Fz d))
    (hFz : (kf (r.m2Fz d)).Nodup) : ((r.m2Pre d).map RItem.kside).Nodup := by
  have hA := m2OldKept_relab_nodup (d := d) hI
  have hM := intervalItems_ks_nodup _ hFz
  have keyA : ∀ it ∈ (r.m2OldKept d).map (r.m2RelabItem d),
      (it.key < r.keyBound ∧ it.key ∉ intervalKeys (r.m2Fz d)) ∨ (r.keyBound ≤ it.key ∧ it.key < 2 * r.keyBound) := by
    intro it hit
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hit
    have hlt := allItems_key_lt (mem_m2OldKept ho)
    rcases relabel_key r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) o with e | ⟨e, -⟩
    · left; rw [Record.m2RelabItem, e]; exact ⟨hlt, hloc o ho⟩
    · right; rw [Record.m2RelabItem, e]; omega
  have keyM : ∀ it ∈ intervalItems (r.m2Fz d), it.key ∈ intervalKeys (r.m2Fz d) ∧ it.key < r.keyBound := by
    intro it hit
    refine ⟨intervalItems_key hit, ?_⟩
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp hit
    have hk := RTree.ritems_key_mem t.2 it hit'
    rcases m2Fz_cases ht with hts | hz
    · exact lt_keyBound_of_tree r (by simp only [Record.trees, List.mem_append]; exact Or.inr hts) hk
    · rw [hz] at hk; exact treeAt_keys_lt hk
  refine nodup_ks_of_count fun v => ?_
  have hc := ksCount_m2Pre (d := d) hI v
  have cA := count_ks_of_nodup hA v
  have cM := count_ks_of_nodup hM v
  have cF : ksCount v [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ≤ 1 := List.count_le_length.trans (by simp)
  have cN : ksCount v [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ≤ 1 := List.count_le_length.trans (by simp)
  -- at most one of the four counts is positive
  by_cases hA0 : 0 < ksCount v ((r.m2OldKept d).map (r.m2RelabItem d))
  · obtain ⟨it, hit, rfl⟩ := ksCount_pos hA0
    have kA := keyA it hit
    have z1 : ksCount it.kside (intervalItems (r.m2Fz d)) = 0 := ksCount_eq_zero fun x hx e => by
      have := keyM x hx; have ek : x.key = it.key := congrArg Prod.fst e
      rcases kA with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (ek ▸ this.1)
      · omega
    have z2 : ksCount it.kside [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = 0 := ksCount_eq_zero fun x hx e => by
      rw [List.mem_singleton] at hx; subst hx
      have ek : 2 * r.keyBound = it.key := congrArg Prod.fst e
      rcases kA with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
    have z3 : ksCount it.kside [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] = 0 := ksCount_eq_zero fun x hx e => by
      rw [List.mem_singleton] at hx; subst hx
      have ek : 2 * r.keyBound = it.key := congrArg Prod.fst e
      rcases kA with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
    omega
  · by_cases hM0 : 0 < ksCount v (intervalItems (r.m2Fz d))
    · obtain ⟨it, hit, rfl⟩ := ksCount_pos hM0
      have kM := keyM it hit
      have z2 : ksCount it.kside [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = 0 := ksCount_eq_zero fun x hx e => by
        rw [List.mem_singleton] at hx; subst hx
        have ek : 2 * r.keyBound = it.key := congrArg Prod.fst e; omega
      have z3 : ksCount it.kside [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] = 0 := ksCount_eq_zero fun x hx e => by
        rw [List.mem_singleton] at hx; subst hx
        have ek : 2 * r.keyBound = it.key := congrArg Prod.fst e; omega
      omega
    · have : ksCount v [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = 0 ∨
          ksCount v [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] = 0 := by
        by_contra hc'
        push_neg at hc'
        obtain ⟨x, hx, e1⟩ := ksCount_pos (Nat.pos_of_ne_zero hc'.1)
        obtain ⟨y, hy, e2⟩ := ksCount_pos (Nat.pos_of_ne_zero hc'.2)
        rw [List.mem_singleton] at hx hy; subst hx; subst hy
        have := e1.trans e2.symm
        simp [RItem.kside] at this
      omega

/-- **The items after the contraction are distinct**, the steps being none, a removal, a merge or an absorption
writing the fresh key `2B + 1` (`hsteps`). -/
theorem m2Core_items_nodup (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hloc : ∀ it ∈ r.m2OldKept d, it.key ∉ intervalKeys (r.m2Fz d)) (hFz : (kf (r.m2Fz d)).Nodup)
    (hsteps : r.m2St d = [] ∨ (∃ k p i, r.m2St d = [.stub k p i]) ∨
      (∃ k₂ n₁ n₂ P, r.m2St d = [.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂ n₁ n₂ P]) ∨
      (∃ kr n m P, r.m2St d = [.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr n m P])) :
    (r'.allItems.map RItem.kside).Nodup := by
  have hP := m2Pre_nodup hI hloc hFz
  have hfresh : ∀ it ∈ r.m2Pre d, it.key ≠ 2 * r.keyBound + 1 := by
    intro it hit e
    rcases mem_m2Pre hit with h1 | h1 | rfl | rfl
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h1
      have hlt := allItems_key_lt (mem_m2OldKept ho)
      rcases relabel_key r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) o with e' | ⟨e', -⟩ <;>
        (rw [Record.m2RelabItem] at e; rw [e'] at e; omega)
    · obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp h1
      have hk := RTree.ritems_key_mem t.2 it hit'
      rcases m2Fz_cases ht with hts | hz
      · have := lt_keyBound_of_tree r (by simp only [Record.trees, List.mem_append]; exact Or.inr hts) hk; omega
      · rw [hz] at hk; have := treeAt_keys_lt hk; omega
    · simp at e
    · simp at e
  rw [m2Core_allItems h]
  rcases hsteps with e | ⟨k, p, i, e⟩ | ⟨k₂, n₁, n₂, P, e⟩ | ⟨kr, n, m, P, e⟩ <;> rw [e] <;>
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
  · exact hP
  · exact stub_nodup hP
  · exact fuse_merge_nodup hP hfresh
  · exact fuse_absorb_nodup hP hfresh

end SymPlGH.Paper.Section14Record
