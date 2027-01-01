module

public import SymPlGH.Even.Direct.Elim.ElimOwnerLifts

/-!
# The coupons of a recipe and the joins inside them

Lemma 14.37, at the typed datum.

Every coupon of a recipe sits at the right lift of its atom (`atomLift`): an end of one of its letters is read in the
coupon at that lift (`endLift_coupon_atom`), at one lift for its two words (`atomLift_src_eq`), and read forward
(`endDual_coupon_atom`). A join inside a coupon of a recipe is a join of the recipe with the factor one
(`joinPartner_coupon_join`, `joinFactor_coupon_join`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Atoms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **The right lift of the atom of an address of a recipe** read at the right lift `ρ` Lemma 13.25: the two arms of a
composite at `ρ`, the first arm of a tensor product at the left lift of the output of the second. -/
def atomLift : Recipe → H → ℕ → H
  | .comp f g, ρ, w => if w ∈ f.addresses then atomLift f ρ w else atomLift g ρ w
  | .tensor f g, ρ, w => if w ∈ f.addresses then
      atomLift f (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) w else atomLift g ρ w
  | _, ρ, _ => ρ

variable {T X ws NT ra cutsAt}

/-- **An end of a letter of a coupon of a recipe is read in its coupon at the right lift of the coupon.** -/
theorem endLift_coupon_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ (ρ : H)
    (e : (ℕ × ℕ) × Bool), (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) →
      endLift T X ws NT ra cutsAt r ρ e =
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) (atomLift T X ws NT ra cutsAt r ρ e.1.1) e
  | .coupon l s t, _, c, hc, ρ, e, _ => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      rfl
  | .identity _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, ρ, e, he => by
      have hmem : ∀ q : Recipe, c ∈ recipeTriples q → e.1.1 ∈ q.addresses := fun q hq => by
        have h := recipeTriples_addresses q c hq
        rcases he with he | he <;> rw [he]
        · exact h.1
        · exact h.2
      rcases List.mem_append.mp hc with h | h
      · have hf := hmem f h
        simp only [endLift, atomLift, hf, ↓reduceIte]
        exact endLift_coupon_atom f (List.nodup_append.mp hnd).1 c h ρ e he
      · have hg := hmem g h
        have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        simp only [endLift, atomLift, hnf, ↓reduceIte]
        exact endLift_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ e he
  | .tensor f g, hnd, c, hc, ρ, e, he => by
      have hmem : ∀ q : Recipe, c ∈ recipeTriples q → e.1.1 ∈ q.addresses := fun q hq => by
        have h := recipeTriples_addresses q c hq
        rcases he with he | he <;> rw [he]
        · exact h.1
        · exact h.2
      rcases List.mem_append.mp hc with h | h
      · have hf := hmem f h
        simp only [endLift, atomLift, hf, ↓reduceIte]
        exact endLift_coupon_atom f (List.nodup_append.mp hnd).1 c h _ e he
      · have hg := hmem g h
        have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        simp only [endLift, atomLift, hnf, ↓reduceIte]
        exact endLift_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ e he

/-- **The two words of a coupon of a recipe are read at one right lift.** -/
theorem atomLift_src_eq : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ ρ : H,
    atomLift T X ws NT ra cutsAt r ρ c.2.1 = atomLift T X ws NT ra cutsAt r ρ c.2.2
  | .coupon _ _ _, _, _, _, _ => rfl
  | .identity _, _, c, hc, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, ρ => by
      rcases List.mem_append.mp hc with h | h
      · have ha := recipeTriples_addresses f c h
        simp only [atomLift, ha.1, ha.2, ↓reduceIte]
        exact atomLift_src_eq f (List.nodup_append.mp hnd).1 c h ρ
      · have ha := recipeTriples_addresses g c h
        have h1 : c.2.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm ha.1
        have h2 : c.2.2 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm ha.2
        simp only [atomLift, h1, h2, ↓reduceIte]
        exact atomLift_src_eq g (List.nodup_append.mp hnd).2.1 c h ρ
  | .tensor f g, hnd, c, hc, ρ => by
      rcases List.mem_append.mp hc with h | h
      · have ha := recipeTriples_addresses f c h
        simp only [atomLift, ha.1, ha.2, ↓reduceIte]
        exact atomLift_src_eq f (List.nodup_append.mp hnd).1 c h _
      · have ha := recipeTriples_addresses g c h
        have h1 : c.2.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm ha.1
        have h2 : c.2.2 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm ha.2
        simp only [atomLift, h1, h2, ↓reduceIte]
        exact atomLift_src_eq g (List.nodup_append.mp hnd).2.1 c h ρ

omit [Group H] in
/-- **The letters of a coupon of a recipe are read forward.** -/
theorem endDual_coupon_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ e : (ℕ × ℕ) × Bool,
    (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) → endDual r e = false
  | .coupon _ _ _, _, _, _, _, _ => rfl
  | .identity _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, e, he => by
      have hmem : ∀ q : Recipe, c ∈ recipeTriples q → e.1.1 ∈ q.addresses := fun q hq => by
        have h := recipeTriples_addresses q c hq
        rcases he with he | he <;> rw [he]
        · exact h.1
        · exact h.2
      rcases List.mem_append.mp hc with h | h
      · simp only [endDual, hmem f h, ↓reduceIte]
        exact endDual_coupon_atom f (List.nodup_append.mp hnd).1 c h e he
      · have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (hmem g h)
        simp only [endDual, hnf, ↓reduceIte]
        exact endDual_coupon_atom g (List.nodup_append.mp hnd).2.1 c h e he
  | .tensor f g, hnd, c, hc, e, he => by
      have hmem : ∀ q : Recipe, c ∈ recipeTriples q → e.1.1 ∈ q.addresses := fun q hq => by
        have h := recipeTriples_addresses q c hq
        rcases he with he | he <;> rw [he]
        · exact h.1
        · exact h.2
      rcases List.mem_append.mp hc with h | h
      · simp only [endDual, hmem f h, ↓reduceIte]
        exact endDual_coupon_atom f (List.nodup_append.mp hnd).1 c h e he
      · have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' (hmem g h)
        simp only [endDual, hnf, ↓reduceIte]
        exact endDual_coupon_atom g (List.nodup_append.mp hnd).2.1 c h e he


end Atoms

section Joins

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (NT : NodeTables R₀.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ws0 : WordProgram)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The ends joined inside a coupon lie on its two words. -/
theorem coupon_join_addr {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e') :
    (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) ∧ (e'.1.1 = c.2.1 ∨ e'.1.1 = c.2.2) := by
  obtain ⟨l, s, t⟩ := c
  simp only [Expr.joinPartner] at h
  split_ifs at h with hl h1 h2
  · refine ⟨Or.inr h1.1, ?_⟩
    split at h
    · split_ifs at h
      · obtain rfl := Option.some.inj h
        exact Or.inl rfl
      · obtain rfl := Option.some.inj h
        exact Or.inr rfl
    · simp at h
  · refine ⟨Or.inl h2.1, ?_⟩
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr rfl

/-- **A join inside a coupon of a recipe is a join of the recipe.** -/
theorem joinPartner_coupon_join (r : Recipe) (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r)
    {e e' : (ℕ × ℕ) × Bool} (h : Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e') :
    Expr.joinPartner ws0 listOne tsrc r e = some e' := by
  have hin : Expr.InsideEnd c e := by
    obtain ⟨l, s, t⟩ := c
    simp only [Expr.joinPartner] at h
    split_ifs at h with hl h1 h2
    · exact Or.inl ⟨h1.1, h1.2.1⟩
    · exact Or.inr ⟨h2.1, h2.2.1⟩
  rw [Expr.joinPartner_insideEnd ws0 listOne tsrc r hnd c hc e hin]
  exact h

/-- **The factor of a join inside a coupon of a recipe is one.** -/
theorem joinFactor_coupon_join : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ (offV : ℕ)
    {e e' : (ℕ × ℕ) × Bool}, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' →
      joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e = .one
  | .coupon _ _ _, _, _, _, _, _, _, _ => rfl
  | .identity _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, offV, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hcf | hcg
      · have hj := joinPartner_coupon_join ws0 listOne tsrc f hf hcf h
        simp only [joinFactor, hj, Option.isSome_some, ↓reduceIte]
        exact joinFactor_coupon_join f hf c hcf offV h
      · have hj := joinPartner_coupon_join ws0 listOne tsrc g hg hcg h
        have hnf : Expr.joinPartner ws0 listOne tsrc f e = none := by
          cases hje : Expr.joinPartner ws0 listOne tsrc f e with
          | none => rfl
          | some y =>
              exfalso
              obtain ⟨h1, -⟩ := Expr.joinPartner_mem ws0 listOne tsrc f hje
              obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
              obtain ⟨h2, -⟩ := Expr.joinPartner_mem ws0 listOne tsrc g hj
              obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
              have ef := ((Expr.mem_posWord ws0).mp hx1).1
              have eg := ((Expr.mem_posWord ws0).mp hx2).1
              exact List.disjoint_of_nodup_append hnd (ef ▸ hw1) (eg ▸ hw2)
        simp only [joinFactor, hnf, hj, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact joinFactor_coupon_join g hg c hcg _ h
  | .tensor f g, hnd, c, hc, offV, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hcf | hcg
      · have hj := joinPartner_coupon_join ws0 listOne tsrc f hf hcf h
        simp only [joinFactor, hj, Option.isSome_some, ↓reduceIte]
        exact joinFactor_coupon_join f hf c hcf offV h
      · have hj := joinPartner_coupon_join ws0 listOne tsrc g hg hcg h
        have hnf : Expr.joinPartner ws0 listOne tsrc f e = none := by
          cases hje : Expr.joinPartner ws0 listOne tsrc f e with
          | none => rfl
          | some y =>
              exfalso
              obtain ⟨h1, -⟩ := Expr.joinPartner_mem ws0 listOne tsrc f hje
              obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
              obtain ⟨h2, -⟩ := Expr.joinPartner_mem ws0 listOne tsrc g hj
              obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
              have ef := ((Expr.mem_posWord ws0).mp hx1).1
              have eg := ((Expr.mem_posWord ws0).mp hx2).1
              exact List.disjoint_of_nodup_append hnd (ef ▸ hw1) (eg ▸ hw2)
        simp only [joinFactor, hnf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact joinFactor_coupon_join g hg c hcg _ h

end Joins

end SymPlGH.Record.Direct
