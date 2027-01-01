module

public import SymPlGH.Paper.Section14RecordNorm

/-!
# The readings after the normal form of a tree (proof of Lemma 14.23, `Trees`)

The items of the readings follow the steps of the normal form (`NormStep.applyItems`, `NormStep.applyAll`). Where
the items that a step replaces stand together in an entry, in the order of the contour (`NormStep.Segments`), the
legs of the entry do not change: the legs of a merged crossing are those of the two crossings, the legs of a new
readout leaf those of the absorbed crossing and of the readout leaf (`NormStep.readingLegs_applyItems`). A removed
crossing drops its legs (`NormStep.readingLegs_applyItems_stub`). Over all steps the legs of an entry are its old
legs without those of the removed crossings (`NormStep.readingLegs_applyAll`). The keys and sides of the items stay
distinct when the new keys are fresh (`NormStep.nodup_applyItems`), and an item after a step is an item before it
that the step does not read, or an item of its new key (`NormStep.mem_applyItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Steps on lists of items -/

theorem NormStep.applyItems_append (x : NormStep) (a b : List RItem) :
    x.applyItems (a ++ b) = x.applyItems a ++ x.applyItems b := by
  cases x <;> simp [NormStep.applyItems, List.filterMap_append, List.filter_append]

theorem NormStep.applyItems_flatten (x : NormStep) : ∀ segs : List (List RItem),
    x.applyItems segs.flatten = (segs.map x.applyItems).flatten
  | [] => by cases x <;> rfl
  | g :: segs => by
    rw [List.flatten_cons, NormStep.applyItems_append, NormStep.applyItems_flatten x segs]
    rfl

theorem NormStep.applyItems_free (x : NormStep) : ∀ g : List RItem, (∀ it ∈ g, ¬ x.Touches it) →
    x.applyItems g = g
  | [], _ => by cases x <;> rfl
  | it :: g, h => by
    have ih := NormStep.applyItems_free x g fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hi := h it List.mem_cons_self
    rcases it with ⟨k, σ, p⟩
    cases x with
    | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.Touches, not_and] at hi
      simp only [NormStep.applyItems] at ih ⊢
      rw [List.filterMap_cons, ih]
      have e₁ : ¬ (k = k₁ ∧ σ.isSome = true) := fun e => hi (.inl e.1) e.2
      have e₂ : ¬ (k = k₂ ∧ σ.isSome = true) := fun e => hi (.inr e.1) e.2
      simp only [e₁, e₂, if_false]
    | absorb key kc kr n m P =>
      simp only [NormStep.Touches, not_or, not_and] at hi
      simp only [NormStep.applyItems] at ih ⊢
      rw [List.filterMap_cons, ih]
      have e₁ : ¬ (k = kc ∧ σ = some false) := fun e => hi.1 e.1 (by rw [e.2]; rfl)
      have e₂ : ¬ ((k = kc ∧ σ = some true) ∨ (k = kr ∧ σ = none)) := by
        rintro (e | e)
        · exact hi.1 e.1 (by rw [e.2]; rfl)
        · exact hi.2 e.1 e.2
      simp only [e₁, e₂, if_false]
    | stub key p₀ inv =>
      simp only [NormStep.Touches, not_and] at hi
      simp only [NormStep.applyItems] at ih ⊢
      rw [List.filter_cons, ih]
      by_cases hk : k = key
      · simp [hk, hi hk]
      · simp [hk]

/-! ## Legs -/

theorem readingLegs_append (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

theorem readingLegs_flatten' (ws : WordProgram) (nm : Naming) : ∀ segs : List (List RItem),
    readingLegs ws nm segs.flatten = (segs.map (readingLegs ws nm)).flatten
  | [] => rfl
  | g :: segs => by rw [List.flatten_cons, readingLegs_append, readingLegs_flatten' ws nm segs]; rfl

/-- **A group that a step replaces keeps its legs.** -/
theorem NormStep.readingLegs_group {x : NormStep} {ws : WordProgram} {nm : Naming} {b : ℕ} (hx : x.Legs ws nm b)
    {g : List RItem} (hg : x.Group ws g) : readingLegs ws nm (x.applyItems g) = readingLegs ws nm g := by
  cases x with
  | stub key p inv => exact absurd hg id
  | merge key k₁ k₂ n₁ n₂ P =>
    obtain ⟨-, -, -, -, hP, hnear, hfar⟩ := hx
    obtain ⟨hne, p₁, p₂, l₁, l₂, rfl | rfl⟩ := hg
    · have hk : k₂ ≠ k₁ := fun e => hne e.symm
      simp only [NormStep.applyItems, List.filterMap_cons, List.filterMap_nil]
      simp [hk, readingLegs, RItem.legs, RItem.sideCode, hP, l₁, l₂, Nat.add_comm n₂ n₁, hnear]
    · have hk : k₂ ≠ k₁ := fun e => hne e.symm
      simp only [NormStep.applyItems, List.filterMap_cons, List.filterMap_nil]
      simp [hk, readingLegs, RItem.legs, RItem.sideCode, hP, l₁, l₂, hfar]
  | absorb key kc kr n m P =>
    obtain ⟨-, -, -, -, hP, hread⟩ := hx
    obtain ⟨p, p', z, l₁, l₂, l₃, rfl⟩ := hg
    simp only [NormStep.applyItems, List.filterMap_cons, List.filterMap_nil]
    by_cases hk : kr = kc
    · subst hk
      simp [readingLegs, RItem.legs, RItem.sideCode, hP, l₁, l₂, l₃, hread]
    · simp [hk, readingLegs, RItem.legs, RItem.sideCode, hP, l₁, l₂, l₃, hread]

/-- **A merge or an absorption keeps the legs of an entry** whose items it reads stand in groups. -/
theorem NormStep.readingLegs_applyItems {x : NormStep} {ws : WordProgram} {nm : Naming} {b : ℕ}
    (hx : x.Legs ws nm b) {l : List RItem} (hs : x.Segments ws l) :
    readingLegs ws nm (x.applyItems l) = readingLegs ws nm l := by
  obtain ⟨segs, rfl, hseg⟩ := hs
  rw [NormStep.applyItems_flatten, readingLegs_flatten', readingLegs_flatten', List.map_map]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  rcases hseg g hg with h | h
  · simp only [Function.comp_apply, NormStep.applyItems_free x g h]
  · exact NormStep.readingLegs_group hx h

theorem flatMap_filter_of_nodup {α : Type} (f : α → List ℕ) (p : α → Bool) :
    ∀ l : List α, (l.flatMap f).Nodup →
      (l.filter p).flatMap f = (l.flatMap f).filter fun n => decide (n ∉ (l.filter fun a => !p a).flatMap f)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨ha, hl, hdis⟩ := h
    have ih := flatMap_filter_of_nodup f p l hl
    have hout : ∀ n ∈ f a, n ∉ (l.filter fun a => !p a).flatMap f := fun n hn hm => by
      obtain ⟨b, hb, hnb⟩ := List.mem_flatMap.mp hm
      exact hdis n hn n (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hnb⟩) rfl
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, if_true, Bool.not_true, Bool.false_eq_true, if_false, List.flatMap_cons,
        List.filter_append, ih]
      congr 1
      exact (List.filter_eq_self.mpr fun n hn => by simpa using hout n hn).symm
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, Bool.not_false, if_true, List.flatMap_cons,
        List.filter_append, ih]
      have e₁ : (f a).filter (fun n => decide (n ∉ f a ++ (l.filter fun a => !p a).flatMap f)) = [] :=
        List.filter_eq_nil_iff.mpr fun n hn => by simp [hn]
      rw [e₁, List.nil_append]
      refine List.filter_congr fun n hn => ?_
      have : n ∉ f a := fun h' => hdis n h' n hn rfl
      simp [this]

/-- **A removed crossing drops its legs** from an entry whose legs are distinct. -/
theorem NormStep.readingLegs_applyItems_stub (ws : WordProgram) (nm : Naming) (key p : ℕ) (inv : Bool)
    (l : List RItem) (h : (readingLegs ws nm l).Nodup) :
    readingLegs ws nm ((NormStep.stub key p inv).applyItems l) =
      (readingLegs ws nm l).filter fun n =>
        decide (n ∉ readingLegs ws nm (l.filter fun it => decide (it.key = key) && it.side.isSome)) := by
  simp only [NormStep.applyItems, readingLegs]
  rw [flatMap_filter_of_nodup _ _ l h]
  simp

/-- The legs dropped by a removed crossing are legs of its sides. -/
theorem mem_readingLegs_stub {ws : WordProgram} {nm : Naming} {key : ℕ} {l : List RItem} {n : ℕ}
    (h : n ∈ readingLegs ws nm (l.filter fun it => decide (it.key = key) && it.side.isSome)) :
    ∃ σ i, (σ = nearSide ∨ σ = farSide) ∧ n = nm key σ i := by
  obtain ⟨it, hit, hn⟩ := List.mem_flatMap.mp h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨-, rfl, hs⟩ := hit
  simp only [RItem.legs, names, List.mem_map, List.mem_range] at hn
  obtain ⟨i, -, rfl⟩ := hn
  refine ⟨it.sideCode, 0 + i, ?_, rfl⟩
  rcases it with ⟨k, σ, q⟩
  rcases σ with _ | ⟨_ | _⟩
  · simp at hs
  · exact .inl rfl
  · exact .inr rfl

/-- **The legs of an entry after all steps**: its old legs, without legs of the sides of the removed crossings,
when the items read by each merge and absorption stand in groups and the legs are distinct. -/
theorem NormStep.readingLegs_applyAll {ws : WordProgram} {nm : Naming} {b : ℕ} :
    ∀ (steps : List NormStep) (l : List RItem), (∀ x ∈ steps, x.Legs ws nm b) → NormStep.AllSegments ws steps l →
      (readingLegs ws nm l).Nodup →
      ∃ D : List ℕ, readingLegs ws nm (NormStep.applyAll steps l) = (readingLegs ws nm l).filter (fun n => decide (n ∉ D)) ∧
        ∀ n ∈ D, ∃ key p inv, NormStep.stub key p inv ∈ steps ∧ ∃ σ i, (σ = nearSide ∨ σ = farSide) ∧ n = nm key σ i
  | [], l, _, _, _ => ⟨[], by simp [NormStep.applyAll], by simp⟩
  | x :: rest, l, hx, ⟨hs, hrest⟩, hnd => by
    have step : ∃ D₁ : List ℕ, readingLegs ws nm (x.applyItems l) =
        (readingLegs ws nm l).filter (fun n => decide (n ∉ D₁)) ∧
        ∀ n ∈ D₁, ∃ key p inv, x = NormStep.stub key p inv ∧ ∃ σ i, (σ = nearSide ∨ σ = farSide) ∧ n = nm key σ i := by
      rcases hs with hs | hs
      · cases x with
        | stub key p inv =>
          exact ⟨_, NormStep.readingLegs_applyItems_stub ws nm key p inv l hnd, fun n hn =>
            ⟨key, p, inv, rfl, mem_readingLegs_stub hn⟩⟩
        | merge => exact absurd hs id
        | absorb => exact absurd hs id
      · refine ⟨[], ?_, by simp⟩
        rw [NormStep.readingLegs_applyItems (hx x List.mem_cons_self) hs]
        simp
    obtain ⟨D₁, e₁, h₁⟩ := step
    have hnd' : (readingLegs ws nm (x.applyItems l)).Nodup := by rw [e₁]; exact hnd.filter _
    obtain ⟨D₂, e₂, h₂⟩ := NormStep.readingLegs_applyAll rest (x.applyItems l)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hrest hnd'
    refine ⟨D₁ ++ D₂, ?_, fun n hn => ?_⟩
    · show readingLegs ws nm (NormStep.applyAll rest (x.applyItems l)) = _
      rw [e₂, e₁, List.filter_filter]
      refine List.filter_congr fun n _ => ?_
      simp [Bool.and_comm]
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨key, p, inv, rfl, hk⟩ := h₁ n hn
        exact ⟨key, p, inv, List.mem_cons_self, hk⟩
      · obtain ⟨key, p, inv, hm, hk⟩ := h₂ n hn
        exact ⟨key, p, inv, List.mem_cons_of_mem _ hm, hk⟩

/-! ## Keys -/

/-- The key that a step gives to its new crossing or readout leaf. -/
def NormStep.newKey : NormStep → ℕ
  | .stub key _ _ => key
  | .merge key _ _ _ _ _ => key
  | .absorb key _ _ _ _ _ => key

/-- **An item after a step** is an item before it that the step does not read, or an item of its new key. -/
theorem NormStep.mem_applyItems {x : NormStep} {l : List RItem} {it : RItem} (h : it ∈ x.applyItems l) :
    (it ∈ l ∧ ¬ x.Touches it) ∨ (it.key = x.newKey ∧ ¬ x.isStub) := by
  cases x with
  | merge key k₁ k₂ n₁ n₂ P =>
    simp only [NormStep.applyItems, List.mem_filterMap] at h
    obtain ⟨a, ha, hf⟩ := h
    by_cases h₁ : a.key = k₁ ∧ a.side.isSome = true
    · rw [if_pos h₁] at hf
      cases hf
      exact .inr ⟨rfl, id⟩
    · rw [if_neg h₁] at hf
      by_cases h₂ : a.key = k₂ ∧ a.side.isSome = true
      · rw [if_pos h₂] at hf; cases hf
      · rw [if_neg h₂] at hf
        cases hf
        refine .inl ⟨ha, fun ht => ?_⟩
        simp only [NormStep.Touches] at ht
        rcases ht.1 with e | e
        · exact h₁ ⟨e, ht.2⟩
        · exact h₂ ⟨e, ht.2⟩
  | absorb key kc kr n m P =>
    simp only [NormStep.applyItems, List.mem_filterMap] at h
    obtain ⟨a, ha, hf⟩ := h
    by_cases h₁ : a.key = kc ∧ a.side = some false
    · rw [if_pos h₁] at hf
      cases hf
      exact .inr ⟨rfl, id⟩
    · rw [if_neg h₁] at hf
      by_cases h₂ : (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)
      · rw [if_pos h₂] at hf; cases hf
      · rw [if_neg h₂] at hf
        cases hf
        refine .inl ⟨ha, fun ht => ?_⟩
        simp only [NormStep.Touches] at ht
        rcases ht with ⟨e, hs⟩ | e
        · cases hσ : it.side with
          | none => rw [hσ] at hs; cases hs
          | some v =>
            cases v
            · exact h₁ ⟨e, hσ⟩
            · exact h₂ (.inl ⟨e, hσ⟩)
        · exact h₂ (.inr e)
  | stub key p inv =>
    simp only [NormStep.applyItems, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h
    refine .inl ⟨h.1, fun ht => ?_⟩
    simp only [NormStep.Touches] at ht
    rcases h.2 with e | e
    · exact e ht.1
    · rw [ht.2] at e; cases e

theorem nodup_filterMap_of {α β : Type} (f : α → Option β) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hinj => by
    rw [List.nodup_cons] at h
    have ih := nodup_filterMap_of f l h.2 fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)
    rw [List.filterMap_cons]
    split
    · exact ih
    · next b hb =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨a', ha', hf⟩ := List.mem_filterMap.mp hm
      exact h.1 (hinj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b hb hf ▸ ha')

/-- The key and side of an item. -/
def RItem.keySide (it : RItem) : ℕ × Option Bool := (it.key, it.side)

/-- The effect of a step on the key and side of an item. -/
def NormStep.applyKey : NormStep → ℕ × Option Bool → Option (ℕ × Option Bool)
  | .merge key k₁ k₂ _ _ _, ks => if ks.1 = k₁ ∧ ks.2.isSome then some (key, ks.2)
      else if ks.1 = k₂ ∧ ks.2.isSome then none else some ks
  | .absorb key kc kr _ _ _, ks => if ks.1 = kc ∧ ks.2 = some false then some (key, none)
      else if (ks.1 = kc ∧ ks.2 = some true) ∨ (ks.1 = kr ∧ ks.2 = none) then none else some ks
  | .stub key _ _, ks => if decide (ks.1 = key) && ks.2.isSome then none else some ks

@[simp] theorem RItem.keySide_mk (k : ℕ) (σ : Option Bool) (q : ℕ) : (⟨k, σ, q⟩ : RItem).keySide = (k, σ) := rfl

theorem NormStep.map_keySide_applyItems (x : NormStep) (l : List RItem) :
    (x.applyItems l).map RItem.keySide = (l.map RItem.keySide).filterMap x.applyKey := by
  induction l with
  | nil => cases x <;> rfl
  | cons it l ih =>
    rw [show it :: l = [it] ++ l from rfl, NormStep.applyItems_append, List.map_append, List.map_append,
      List.filterMap_append, ih]
    congr 1
    rcases it with ⟨k, σ, q⟩
    cases x with
    | merge key k₁ k₂ n₁ n₂ P =>
      simp only [NormStep.applyItems, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        NormStep.applyKey, RItem.keySide]
      by_cases c₁ : k = k₁ <;> by_cases c₂ : k = k₂ <;> rcases σ with _ | _ | _ <;> simp_all
    | absorb key kc kr n m P =>
      simp only [NormStep.applyItems, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        NormStep.applyKey, RItem.keySide]
      by_cases c₁ : k = kc <;> by_cases c₂ : k = kr <;> rcases σ with _ | _ | _ <;> simp_all
    | stub key p inv =>
      simp only [NormStep.applyItems, List.filter_cons, List.filter_nil, List.filterMap_cons, List.filterMap_nil,
        List.map_cons, List.map_nil, NormStep.applyKey, RItem.keySide]
      by_cases hk : k = key <;> cases σ <;> simp_all

/-- **The keys and sides of the items stay distinct** after a step whose new key no item has. -/
theorem NormStep.nodup_applyItems (x : NormStep) (l : List RItem) (h : (l.map RItem.keySide).Nodup)
    (hfresh : ∀ it ∈ l, it.key ≠ x.newKey ∨ x.isStub) :
    ((x.applyItems l).map RItem.keySide).Nodup := by
  rw [NormStep.map_keySide_applyItems]
  have hf : ∀ a ∈ l.map RItem.keySide, a.1 ≠ x.newKey ∨ x.isStub := fun a ha => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    exact hfresh it hit
  refine nodup_filterMap_of _ _ h fun a ha a' ha' b hb hb' => ?_
  have f := hf a ha
  have f' := hf a' ha'
  obtain ⟨k, σ⟩ := a
  obtain ⟨k', σ'⟩ := a'
  cases x with
  | stub key p inv =>
    simp only [NormStep.applyKey] at hb hb'
    split_ifs at hb hb' <;> simp only [Option.some.injEq, reduceCtorEq] at hb hb' <;> subst hb <;> simp_all
  | merge key k₁ k₂ n₁ n₂ P =>
    simp only [NormStep.isStub, NormStep.newKey, or_false] at f f'
    simp only [NormStep.applyKey] at hb hb'
    split_ifs at hb hb' <;> simp only [Option.some.injEq, reduceCtorEq] at hb hb' <;> subst hb <;> simp_all
  | absorb key kc kr n m P =>
    simp only [NormStep.isStub, NormStep.newKey, or_false] at f f'
    simp only [NormStep.applyKey] at hb hb'
    split_ifs at hb hb' <;> simp only [Option.some.injEq, reduceCtorEq] at hb hb' <;> subst hb <;> simp_all

end SymPlGH.Paper.Section14Record
