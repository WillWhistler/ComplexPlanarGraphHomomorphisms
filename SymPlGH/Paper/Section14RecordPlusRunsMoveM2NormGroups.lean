module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorb
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNodup

/-!
# Groups of sides from distinct keys and sides (Lemma 14.23)

When the keys and sides of all items of a list of entries are distinct, an item can stand in one entry only
(`entry_ks_unique`). So when the near sides of two crossings stand together in one entry and their far sides together in
one entry, every entry is in groups for their merging (`mergeSegs_of_groups`); likewise for an absorption
(`absorbSegs_of_group`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An item stands in one entry only** when the keys and sides of all items are distinct. -/
theorem entry_ks_unique : ∀ {E : List (List RItem)}, (E.flatten.map RItem.kside).Nodup → ∀ {e e' : List RItem},
    e ∈ E → e' ∈ E → ∀ {x y : RItem}, x ∈ e → y ∈ e' → x.kside = y.kside → e = e'
  | [], _, _, _, he, _, _, _, _, _, _ => by simp at he
  | a :: E, h, e, e', he, he', x, y, hx, hy, hk => by
    rw [List.flatten_cons, List.map_append, List.nodup_append] at h
    obtain ⟨-, hE, hdis⟩ := h
    rcases List.mem_cons.mp he with h1 | h1 <;> rcases List.mem_cons.mp he' with h2 | h2
    · rw [h1, h2]
    · subst h1
      exact absurd hk (hdis _ (List.mem_map_of_mem hx) _
        (List.mem_map_of_mem (List.mem_flatten.mpr ⟨e', h2, hy⟩)))
    · subst h2
      exact absurd hk.symm (hdis _ (List.mem_map_of_mem hy) _
        (List.mem_map_of_mem (List.mem_flatten.mpr ⟨e, h1, hx⟩)))
    · exact entry_ks_unique hE h1 h2 hx hy hk

theorem segs_entry_ks_nodup {E : List (List RItem)} (h : (E.flatten.map RItem.kside).Nodup) {e : List RItem} (he : e ∈ E) :
    (e.map RItem.kside).Nodup :=
  h.sublist ((List.sublist_flatten_of_mem he).map _)

/-- An item before a given one in an entry with distinct keys and sides has another key or side. -/
theorem ks_ne_of_split {A B : List RItem} {x y : RItem} (h : ((A ++ y :: B).map RItem.kside).Nodup)
    (hx : x ∈ A ∨ x ∈ B) : x.kside ≠ y.kside := by
  rw [List.map_append, List.map_cons] at h
  rcases hx with hx | hx
  · intro e
    have := (List.nodup_append.mp h).2.2 _ (List.mem_map_of_mem hx) _ List.mem_cons_self
    exact this e
  · intro e
    have h' := (List.nodup_append.mp h).2.1
    rw [List.nodup_cons] at h'
    exact h'.1 (e ▸ List.mem_map_of_mem hx)

theorem mergeTouch_ks {k₁ k₂ : ℕ} {it : RItem} (h : MergeTouch k₁ k₂ it) :
    it.kside = (k₁, some false) ∨ it.kside = (k₁, some true) ∨ it.kside = (k₂, some false) ∨
      it.kside = (k₂, some true) := by
  obtain ⟨hk, hs⟩ := h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  unfold RItem.kside
  rcases hk with hk | hk <;> cases b <;> simp [hk, hb]

theorem absorbTouch_ks {kc kr : ℕ} {it : RItem} (h : AbsorbTouch kc kr it) :
    it.kside = (kc, some false) ∨ it.kside = (kc, some true) ∨ it.kside = (kr, none) := by
  unfold RItem.kside
  rcases h with ⟨hk, hs⟩ | ⟨hk, hs⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    cases b <;> simp [hk, hb]
  · simp [hk, hs]

theorem ks_ne_of_split' {l P Q : List RItem} {x y : RItem} (h : (l.map RItem.kside).Nodup) (hl : l = P ++ y :: Q)
    (hx : x ∈ P ∨ x ∈ Q) : x.kside ≠ y.kside := by
  subst hl; exact ks_ne_of_split h hx

section Merge

variable {E : List (List RItem)} (hnd : (E.flatten.map RItem.kside).Nodup) {k₁ k₂ p₁ p₂ : ℕ}
  {eN eF : List RItem} (hN : eN ∈ E) (hF : eF ∈ E) {AN BN AF BF : List RItem}
  (hNf : eN = AN ++ ⟨k₁, some false, p₁⟩ :: ⟨k₂, some false, p₂⟩ :: BN)
  (hFf : eF = AF ++ ⟨k₂, some true, p₂⟩ :: ⟨k₁, some true, p₁⟩ :: BF)
include hnd hN hF hNf hFf

/-- **Every entry is in groups for the merging** when the near sides stand together in one entry and the far sides
in one entry, and an entry holding both holds both groups. -/
theorem mergeSegs_of_groups {e : List RItem} (he : e ∈ E)
    (hboth : e = eN → e = eF → ∃ A M B : List RItem,
      e = A ++ ⟨k₁, some false, p₁⟩ :: ⟨k₂, some false, p₂⟩ :: M ++ ⟨k₂, some true, p₂⟩ :: ⟨k₁, some true, p₁⟩ :: B) :
    MergeSegs k₁ k₂ p₁ p₂ e := by
  have hen := segs_entry_ks_nodup hnd he
  -- a touching item names one of the four sides, which stand in `eN` or `eF`
  have where_ : ∀ x ∈ e, MergeTouch k₁ k₂ x →
      (e = eN ∧ (x.kside = (k₁, some false) ∨ x.kside = (k₂, some false))) ∨
        (e = eF ∧ (x.kside = (k₂, some true) ∨ x.kside = (k₁, some true))) := by
    intro x hx ht
    have mN₀ : (⟨k₁, some false, p₁⟩ : RItem) ∈ eN := by rw [hNf]; simp
    have mN₂ : (⟨k₂, some false, p₂⟩ : RItem) ∈ eN := by rw [hNf]; simp
    have mF₂ : (⟨k₂, some true, p₂⟩ : RItem) ∈ eF := by rw [hFf]; simp
    have mF₀ : (⟨k₁, some true, p₁⟩ : RItem) ∈ eF := by rw [hFf]; simp
    rcases mergeTouch_ks ht with h | h | h | h
    · exact Or.inl ⟨entry_ks_unique hnd he hN hx mN₀ h, Or.inl h⟩
    · exact Or.inr ⟨entry_ks_unique hnd he hF hx mF₀ h, Or.inr h⟩
    · exact Or.inl ⟨entry_ks_unique hnd he hN hx mN₂ h, Or.inr h⟩
    · exact Or.inr ⟨entry_ks_unique hnd he hF hx mF₂ h, Or.inl h⟩
  by_cases h₁ : e = eN <;> by_cases h₂ : e = eF
  · obtain ⟨A, M, B, rfl⟩ := hboth h₁ h₂
    refine ⟨[A, [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩], M, [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩], B],
      by simp, ?_⟩
    have free : ∀ x, x ∈ A ∨ x ∈ M ∨ x ∈ B → ¬ MergeTouch k₁ k₂ x := by
      intro x hx ht
      rcases mergeTouch_ks ht with h | h | h | h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₁, some false, p₁⟩ : RItem)) (P := A) (Q := ⟨k₂, some false, p₂⟩ :: M ++ ⟨k₂, some true, p₂⟩ ::
          ⟨k₁, some true, p₁⟩ :: B) (by simp) (by rcases hx with hx | hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₁, some true, p₁⟩ : RItem)) (P := A ++ ⟨k₁, some false, p₁⟩ :: ⟨k₂, some false, p₂⟩ :: M ++
          [⟨k₂, some true, p₂⟩]) (Q := B) (by simp) (by rcases hx with hx | hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₂, some false, p₂⟩ : RItem)) (P := A ++ [⟨k₁, some false, p₁⟩]) (Q := M ++ ⟨k₂, some true, p₂⟩ ::
          ⟨k₁, some true, p₁⟩ :: B) (by simp) (by rcases hx with hx | hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₂, some true, p₂⟩ : RItem)) (P := A ++ ⟨k₁, some false, p₁⟩ :: ⟨k₂, some false, p₂⟩ :: M)
          (Q := ⟨k₁, some true, p₁⟩ :: B) (by simp) (by rcases hx with hx | hx | hx <;> simp [hx]) h
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl fun x hx => free x (Or.inl hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl fun x hx => free x (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl fun x hx => free x (Or.inr (Or.inr hx))
  · subst h₁
    refine ⟨[AN, [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩], BN], by simp [hNf], ?_⟩
    have free : ∀ x, x ∈ AN ∨ x ∈ BN → ¬ MergeTouch k₁ k₂ x := by
      intro x hx ht
      have hxe : x ∈ e := by rw [hNf]; rcases hx with hx | hx <;> simp [hx]
      rcases where_ x hxe ht with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₁, some false, p₁⟩ : RItem)) (P := AN) (Q := ⟨k₂, some false, p₂⟩ :: BN) hNf
          (by rcases hx with hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₂, some false, p₂⟩ : RItem)) (P := AN ++ [⟨k₁, some false, p₁⟩]) (Q := BN) (by rw [hNf]; simp)
          (by rcases hx with hx | hx <;> simp [hx]) h
      · exact h₂ h
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl fun x hx => free x (Or.inl hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl fun x hx => free x (Or.inr hx)
  · subst h₂
    refine ⟨[AF, [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩], BF], by simp [hFf], ?_⟩
    have free : ∀ x, x ∈ AF ∨ x ∈ BF → ¬ MergeTouch k₁ k₂ x := by
      intro x hx ht
      have hxe : x ∈ e := by rw [hFf]; rcases hx with hx | hx <;> simp [hx]
      rcases where_ x hxe ht with ⟨h, -⟩ | ⟨-, h | h⟩
      · exact h₁ h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₂, some true, p₂⟩ : RItem)) (P := AF) (Q := ⟨k₁, some true, p₁⟩ :: BF) hFf
          (by rcases hx with hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨k₁, some true, p₁⟩ : RItem)) (P := AF ++ [⟨k₂, some true, p₂⟩]) (Q := BF) (by rw [hFf]; simp)
          (by rcases hx with hx | hx <;> simp [hx]) h
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl fun x hx => free x (Or.inl hx)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl fun x hx => free x (Or.inr hx)
  · refine ⟨[e], by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    refine Or.inl fun x hx ht => ?_
    rcases where_ x hx ht with ⟨h, -⟩ | ⟨h, -⟩
    · exact h₁ h
    · exact h₂ h

end Merge

/-- **Every entry is in groups for the absorption** when the near side, the readout leaf and the far side stand
together in one entry. -/
theorem absorbSegs_of_group {E : List (List RItem)} (hnd : (E.flatten.map RItem.kside).Nodup) {kc kr pc z : ℕ}
    {eN : List RItem} (hN : eN ∈ E) {AN BN : List RItem}
    (hNf : eN = AN ++ ⟨kc, some false, pc⟩ :: ⟨kr, none, z⟩ :: ⟨kc, some true, pc⟩ :: BN)
    {e : List RItem} (he : e ∈ E) : AbsorbSegs kc kr pc z e := by
  have hen := segs_entry_ks_nodup hnd he
  have mN₀ : (⟨kc, some false, pc⟩ : RItem) ∈ eN := by rw [hNf]; simp
  have mR : (⟨kr, none, z⟩ : RItem) ∈ eN := by rw [hNf]; simp
  have mF₀ : (⟨kc, some true, pc⟩ : RItem) ∈ eN := by rw [hNf]; simp
  have where_ : ∀ x ∈ e, AbsorbTouch kc kr x → e = eN := by
    intro x hx ht
    rcases absorbTouch_ks ht with h | h | h
    · exact entry_ks_unique hnd he hN hx mN₀ h
    · exact entry_ks_unique hnd he hN hx mF₀ h
    · exact entry_ks_unique hnd he hN hx mR h
  by_cases h₁ : e = eN
  · subst h₁
    refine ⟨[AN, [⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩], BN], by simp [hNf], ?_⟩
    have free : ∀ x, x ∈ AN ∨ x ∈ BN → ¬ AbsorbTouch kc kr x := by
      intro x hx ht
      rcases absorbTouch_ks ht with h | h | h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨kc, some false, pc⟩ : RItem)) (P := AN) (Q := ⟨kr, none, z⟩ :: ⟨kc, some true, pc⟩ :: BN) hNf
          (by rcases hx with hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨kc, some true, pc⟩ : RItem)) (P := AN ++ [⟨kc, some false, pc⟩, ⟨kr, none, z⟩]) (Q := BN)
          (by rw [hNf]; simp) (by rcases hx with hx | hx <;> simp [hx]) h
      · exact ks_ne_of_split' hen (x := x) (y := (⟨kr, none, z⟩ : RItem)) (P := AN ++ [⟨kc, some false, pc⟩]) (Q := ⟨kc, some true, pc⟩ :: BN)
          (by rw [hNf]; simp) (by rcases hx with hx | hx <;> simp [hx]) h
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl fun x hx => free x (Or.inl hx)
    · exact Or.inr rfl
    · exact Or.inl fun x hx => free x (Or.inr hx)
  · refine ⟨[e], by simp, ?_⟩
    intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact Or.inl fun x hx ht => h₁ (where_ x hx ht)

end SymPlGH.Paper.Section14Record
