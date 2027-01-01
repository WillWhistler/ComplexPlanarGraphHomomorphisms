module

public import SymPlGH.Paper.Section14RecordMoveM2InvKeys
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The items that the steps of the normal form leave alone (proof of Lemma 14.23)

A step of the normal form changes only the items of the keys it names (`NormStep.touched`): the two merged crossings,
the absorbed crossing and readout leaf, a removed crossing. Items of other keys pass through the steps unchanged and
in place (`fuseSteps_append_of_untouched`), so a prefix of such items stays a prefix (`prefix_fuseSteps`). The keys
that the steps of the normal form of a tree name are keys of the tree or fresh keys (`RTree.norm_touched`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

/-- **The keys whose items a step changes.** -/
def NormStep.touched : NormStep → List ℕ
  | .stub key _ _ => [key]
  | .merge _ k₁ k₂ _ _ _ => [k₁, k₂]
  | .absorb _ kc kr _ _ _ => [kc, kr]

theorem NormStep.fuse_append (x : NormStep) (l₁ l₂ : List RItem) : x.fuse (l₁ ++ l₂) = x.fuse l₁ ++ x.fuse l₂ := by
  cases x <;> simp [NormStep.fuse, List.filterMap_append, List.filter_append]

theorem NormStep.fuse_of_untouched (x : NormStep) (l : List RItem) (h : ∀ it ∈ l, it.key ∉ x.touched) :
    x.fuse l = l := by
  cases x with
  | stub key _ _ =>
    simp only [NormStep.fuse]
    refine List.filter_eq_self.mpr fun it hit => ?_
    have := h it hit
    simp only [NormStep.touched, List.mem_singleton] at this
    simp [this]
  | merge key k₁ k₂ _ _ P =>
    simp only [NormStep.fuse]
    rw [List.filterMap_congr (g := some) rfl fun it hit => ?_]
    · simp
    · have := h it hit
      simp only [NormStep.touched, List.mem_cons, not_or, List.not_mem_nil] at this
      simp [this.1, this.2.1]
  | absorb key kc kr _ _ P =>
    simp only [NormStep.fuse]
    rw [List.filterMap_congr (g := some) rfl fun it hit => ?_]
    · simp
    · have := h it hit
      simp only [NormStep.touched, List.mem_cons, not_or, List.not_mem_nil] at this
      simp [this.1, this.2.1]

theorem fuseSteps_append : ∀ (steps : List NormStep) (l₁ l₂ : List RItem),
    fuseSteps steps (l₁ ++ l₂) = fuseSteps steps l₁ ++ fuseSteps steps l₂
  | [], _, _ => rfl
  | x :: steps, l₁, l₂ => by
    simp only [fuseSteps, List.foldl_cons] at *
    rw [NormStep.fuse_append]
    exact fuseSteps_append steps _ _

theorem fuseSteps_of_untouched : ∀ (steps : List NormStep) (l : List RItem),
    (∀ x ∈ steps, ∀ it ∈ l, it.key ∉ x.touched) → fuseSteps steps l = l
  | [], _, _ => rfl
  | x :: steps, l, h => by
    simp only [fuseSteps, List.foldl_cons] at *
    rw [NormStep.fuse_of_untouched x l (h x List.mem_cons_self)]
    exact fuseSteps_of_untouched steps l fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **A prefix of items that the steps leave alone stays a prefix.** -/
theorem prefix_fuseSteps (steps : List NormStep) {l₁ l : List RItem} (hp : l₁ <+: l)
    (h : ∀ x ∈ steps, ∀ it ∈ l₁, it.key ∉ x.touched) : l₁ <+: fuseSteps steps l := by
  obtain ⟨l₂, rfl⟩ := hp
  rw [fuseSteps_append, fuseSteps_of_untouched steps l₁ h]
  exact List.prefix_append _ _

/-! ## The keys that the normal form names -/

theorem RTree.crossOn_touched (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    ∀ x ∈ (RTree.crossOn key p inv c s).2.2, ∀ κ ∈ x.touched, κ = key ∨ κ ∈ c.keys := by
  match c with
  | .equality .nil => simp [RTree.crossOn, NormStep.touched]
  | .crossing k₂ p₂ inv₂ c₂ => simp [RTree.crossOn, NormStep.touched, RTree.keys]
  | .readout kr k z d => simp [RTree.crossOn, NormStep.touched, RTree.keys]
  | .equality (.cons t rest) => simp [RTree.crossOn]
  | .corner c => simp [RTree.crossOn]

mutual
/-- **The steps of the normal form name keys of the tree or fresh keys.** -/
theorem RTree.norm_touched : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup → (∀ κ ∈ t.keys, κ < s.2) →
    ∀ x ∈ (t.norm s).2.2, ∀ κ ∈ x.touched, κ ∈ t.keys ∨ s.2 ≤ κ
  | .equality cs, s, hnd, hlt => by
    simp only [RTree.keys] at hnd hlt
    simpa [RTree.norm, RTree.keys] using RForest.norm_touched cs s hnd hlt
  | .crossing key p inv c, s, hnd, hlt => by
    simp only [RTree.keys, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hlt
    intro x hx κ hκ
    simp only [RTree.norm, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases RTree.norm_touched c s hnd.2 hlt.2 x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · exact Or.inr h
    · rcases RTree.crossOn_touched key p inv (c.norm s).1 (c.norm s).2.1 x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · rcases (RTree.norm_keys c s hnd.2 hlt.2).2.1 κ h with h' | h'
        · exact Or.inl (by simp [RTree.keys, h'])
        · exact Or.inr h'.1
  | .readout _ _ _ _, s, _, _ => by simp [RTree.norm]
  | .corner _, s, _, _ => by simp [RTree.norm]

/-- The steps of the normal form of a forest name keys of the forest or fresh keys. -/
theorem RForest.norm_touched : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup → (∀ κ ∈ cs.keys, κ < s.2) →
    ∀ x ∈ (cs.norm s).2.2, ∀ κ ∈ x.touched, κ ∈ cs.keys ∨ s.2 ≤ κ
  | .nil, s, _, _ => by simp [RForest.norm]
  | .cons t rest, s, hnd, hlt => by
    simp only [RForest.keys, List.nodup_append, List.mem_append] at hnd hlt
    intro x hx κ hκ
    simp only [RForest.norm, List.mem_append] at hx
    have ht := RTree.norm_keys t s hnd.1 fun κ h => hlt κ (Or.inl h)
    rcases hx with hx | hx
    · rcases RTree.norm_touched t s hnd.1 (fun κ h => hlt κ (Or.inl h)) x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr h
    · have hlt' : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => by have := hlt κ (Or.inr h); omega
      rcases RForest.norm_touched rest (t.norm s).2.1 hnd.2.1 hlt' x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr (by have := ht.2.2; omega)
end

end SymPlGH.Paper.Section14Record
