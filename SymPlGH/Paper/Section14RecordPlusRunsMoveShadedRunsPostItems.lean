module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStubDrop

/-!
# The items after the normal forms, with the removed crossings taken out first (proof of Lemma 14.23)

The steps of the normal forms act on a reading item by item (`NormStep.applyAll_append`). When the removals are of
keys of `S`, and the other steps touch no key of `S`, taking out the items of the keys of `S` before the steps and
leaving out the removals gives the items after all the steps with those items taken out
(`NormStep.applyAll_filter_stubs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The keys a step of the normal form reads or writes. -/
def NormStep.keysOf : NormStep → List ℕ
  | .merge key k₁ k₂ _ _ _ => [key, k₁, k₂]
  | .absorb key kc kr _ _ _ => [key, kc, kr]
  | .stub _ _ _ => []

/-- Whether a step of the normal form is a removal. -/
def NormStep.isStubB : NormStep → Bool
  | .stub _ _ _ => true
  | _ => false

theorem TStep.keysOf_step (x : TStep) : x.step.keysOf = x.keysOf := by
  cases x <;> rfl

theorem TStep.isStub_step (x : TStep) : x.step.isStubB = x.isStub := by
  cases x <;> rfl

theorem NormStep.applyAll_nil' : ∀ steps : List NormStep, NormStep.applyAll steps [] = []
  | [] => rfl
  | x :: xs => by
    show NormStep.applyAll xs (x.applyItems []) = []
    have : x.applyItems [] = [] := by cases x <;> rfl
    rw [this]; exact NormStep.applyAll_nil' xs

theorem NormStep.applyAll_flatten (steps : List NormStep) : ∀ Ls : List (List RItem),
    NormStep.applyAll steps Ls.flatten = (Ls.map (NormStep.applyAll steps)).flatten
  | [] => NormStep.applyAll_nil' steps
  | l :: Ls => by
    rw [List.flatten_cons, NormStep.applyAll_append_items, NormStep.applyAll_flatten steps Ls]; rfl

theorem filter_filterMap_comm (g : RItem → Bool) (f : RItem → Option RItem)
    (h : ∀ a, (f a).filter g = if g a then f a else none) (l : List RItem) :
    (l.filterMap f).filter g = (l.filter g).filterMap f := by
  rw [List.filter_filterMap, List.filterMap_filter]
  exact List.filterMap_congr rfl (fun a _ => h a)

/-- **The removals left out on readings with the items of their keys taken out.** -/
theorem NormStep.applyAll_filter_stubs (S : List ℕ) : ∀ (steps : List NormStep),
    (∀ x ∈ steps, ∀ κ ∈ x.keysOf, κ ∉ S) → (∀ key p inv, NormStep.stub key p inv ∈ steps → key ∈ S) →
    ∀ l : List RItem, (∀ it ∈ l, it.key ∈ S → it.side.isSome) →
    (NormStep.applyAll steps l).filter (fun it => decide (it.key ∉ S)) =
      NormStep.applyAll (steps.filter fun x => !x.isStubB) (l.filter fun it => decide (it.key ∉ S))
  | [], _, _, l, _ => rfl
  | x :: xs, hk, hs, l, hl => by
    have hk' : ∀ y ∈ xs, ∀ κ ∈ y.keysOf, κ ∉ S := fun y hy => hk y (List.mem_cons_of_mem _ hy)
    have hs' : ∀ key p inv, NormStep.stub key p inv ∈ xs → key ∈ S := fun key p inv hm =>
      hs key p inv (List.mem_cons_of_mem _ hm)
    show (NormStep.applyAll xs (x.applyItems l)).filter _ = _
    cases x with
    | stub key p inv =>
      have hkS : key ∈ S := hs key p inv List.mem_cons_self
      change (NormStep.applyAll xs (l.filter fun it => !(decide (it.key = key) && it.side.isSome))).filter _ = _
      rw [NormStep.applyAll_filter_stubs S xs hk' hs' _ (fun it hit => hl it (List.mem_filter.mp hit).1)]
      simp only [List.filter_cons, NormStep.isStubB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1
      simp only [NormStep.applyItems, List.filter_filter]
      refine List.filter_congr fun it hit => ?_
      by_cases h1 : it.key = key
      · have : it.key ∈ S := h1 ▸ hkS
        simp [this]
      · simp [h1]
    | merge key k₁ k₂ n₁ n₂ P =>
      have hkS : ∀ κ ∈ [key, k₁, k₂], κ ∉ S := hk _ List.mem_cons_self
      have hkey : key ∉ S := hkS key (by simp)
      have hk₁ : k₁ ∉ S := hkS k₁ (by simp)
      have hk₂ : k₂ ∉ S := hkS k₂ (by simp)
      rw [NormStep.applyAll_filter_stubs S xs hk' hs']
      · simp only [List.filter_cons, NormStep.isStubB, Bool.not_false, ↓reduceIte]
        show NormStep.applyAll _ _ = NormStep.applyAll _ ((NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems _)
        congr 1
        simp only [NormStep.applyItems]
        refine filter_filterMap_comm _ _ (fun a => ?_) l
        by_cases ha : a.key ∈ S
        · have n₁ : ¬(a.key = k₁ ∧ a.side.isSome = true) := fun e => hk₁ (e.1 ▸ ha)
          have n₂ : ¬(a.key = k₂ ∧ a.side.isSome = true) := fun e => hk₂ (e.1 ▸ ha)
          simp only [n₁, n₂, ↓reduceIte]; simp [ha]
        · have hga : decide (a.key ∉ S) = true := by simp [ha]
          simp only [hga, ↓reduceIte]
          split_ifs <;> simp [ha, hkey]
      · intro it hit hS'
        simp only [NormStep.applyItems, List.mem_filterMap] at hit
        obtain ⟨a, ha, hae⟩ := hit
        by_cases e₁ : a.key = k₁ ∧ a.side.isSome = true
        · simp only [e₁, ↓reduceIte] at hae; obtain rfl := Option.some.inj hae; exact absurd hS' hkey
        · simp only [e₁, ↓reduceIte] at hae
          by_cases e₂ : a.key = k₂ ∧ a.side.isSome = true
          · simp only [e₂, ↓reduceIte] at hae; cases hae
          · simp only [e₂, ↓reduceIte] at hae; obtain rfl := Option.some.inj hae; exact hl _ ha hS'
    | absorb key kc kr n m P =>
      have hkS : ∀ κ ∈ [key, kc, kr], κ ∉ S := hk _ List.mem_cons_self
      have hkey : key ∉ S := hkS key (by simp)
      have hkc : kc ∉ S := hkS kc (by simp)
      have hkr : kr ∉ S := hkS kr (by simp)
      rw [NormStep.applyAll_filter_stubs S xs hk' hs']
      · simp only [List.filter_cons, NormStep.isStubB, Bool.not_false, ↓reduceIte]
        show NormStep.applyAll _ _ = NormStep.applyAll _ ((NormStep.absorb key kc kr n m P).applyItems _)
        congr 1
        simp only [NormStep.applyItems]
        refine filter_filterMap_comm _ _ (fun a => ?_) l
        by_cases ha : a.key ∈ S
        · have n₁ : ¬(a.key = kc ∧ a.side = some false) := fun e => hkc (e.1 ▸ ha)
          have n₂ : ¬((a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)) := by
            rintro (e | e)
            · exact hkc (e.1 ▸ ha)
            · exact hkr (e.1 ▸ ha)
          simp only [n₁, n₂, ↓reduceIte]; simp [ha]
        · have hga : decide (a.key ∉ S) = true := by simp [ha]
          simp only [hga, ↓reduceIte]
          split_ifs <;> simp [ha, hkey]
      · intro it hit hS'
        simp only [NormStep.applyItems, List.mem_filterMap] at hit
        obtain ⟨a, ha, hae⟩ := hit
        by_cases e₁ : a.key = kc ∧ a.side = some false
        · simp only [e₁, ↓reduceIte] at hae; obtain rfl := Option.some.inj hae; exact absurd hS' hkey
        · simp only [e₁, ↓reduceIte] at hae
          by_cases e₂ : (a.key = kc ∧ a.side = some true) ∨ (a.key = kr ∧ a.side = none)
          · simp only [e₂, ↓reduceIte] at hae; cases hae
          · simp only [e₂, ↓reduceIte] at hae; obtain rfl := Option.some.inj hae; exact hl _ ha hS'

end SymPlGH.Paper.Section14Record
