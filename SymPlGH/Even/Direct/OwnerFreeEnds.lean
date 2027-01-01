module

public import SymPlGH.Even.Direct.RecipeAnchorsCompose

/-!
# The ends without a partner of a recipe

Lemma 14.34 (a strand is a path through the nodes; it ends at a port, or at a
leg of a bounded coupon that is not a continuation).

In a typed recipe an end without a partner through a join is an end of the source or of the target of the recipe, or
an end inside one of its coupons (`free_cases`): the ends of an identity, a cup and a cap all lie on the boundary, and
across the middle word of a composite every end faces an end of the other arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The letters of a composite or of a tensor product are those of its arms. -/
theorem mem_positions_append {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ}
    (h : x ∈ positions ws (.comp f g) ∨ x ∈ positions ws (.tensor f g)) :
    x ∈ positions ws f ∨ x ∈ positions ws g := by
  rcases h with h | h <;>
    simpa only [positions, SymPlGH.Record.Direct.Expr.addresses, List.flatMap_append, List.mem_append] using h

/-- An alternative of two options is none exactly when both are. -/
theorem orElse_eq_none' {α : Type} (a b : Option α) : (a.orElse fun _ => b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp [Option.orElse]

/-- **An end without a partner is a boundary end or an end inside a coupon** (Section 14), in a typed recipe. -/
theorem free_cases : ∀ (r : SymPlGH.Record.Direct.Expr), r.Typed ws →
    ∀ e : (ℕ × ℕ) × Bool, e.1 ∈ positions ws r → joinPartner ws listOne tsrc r e = none →
      e ∈ srcEnds ws r ∨ e ∈ tgtEnds ws r ∨ ∃ c ∈ recipeTriples r, InsideEnd c e
  | .coupon l s t, _, ⟨x, b⟩, hx, _ => by
      simp only [positions, SymPlGH.Record.Direct.Expr.addresses, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx <;> cases b
      · exact Or.inl (by simp [srcEnds, srcPos, hx])
      · exact Or.inr (Or.inr ⟨(l, s, t), by simp [recipeTriples], Or.inr ⟨((mem_posWord ws).mp hx).1, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨(l, s, t), by simp [recipeTriples], Or.inl ⟨((mem_posWord ws).mp hx).1, rfl⟩⟩)
      · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos, hx]))
  | .identity w, _, ⟨x, b⟩, hx, _ => by
      simp only [positions, SymPlGH.Record.Direct.Expr.addresses, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hx
      cases b
      · exact Or.inl (by simp [srcEnds, srcPos, hx])
      · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos, hx]))
  | .cup w, _, ⟨x, b⟩, hx, _ => by
      simp only [positions, SymPlGH.Record.Direct.Expr.addresses, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hx
      cases b
      · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos, hx]))
      · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos, hx]))
  | .cap w, _, ⟨x, b⟩, hx, _ => by
      simp only [positions, SymPlGH.Record.Direct.Expr.addresses, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hx
      cases b
      · exact Or.inl (by simp [srcEnds, srcPos, hx])
      · exact Or.inl (by simp [srcEnds, srcPos, hx])
  | .comp f g, hTy, e, hx, hfree => by
      have hl := length_mid hTy
      simp only [joinPartner, orElse_eq_none'] at hfree
      obtain ⟨hf, hg, hm⟩ := hfree
      have hmid : e ∉ tgtEnds ws f ∧ e ∉ srcEnds ws g := by
        constructor
        · intro ht
          simp only [ht, ↓reduceIte] at hm
          have hi : (tgtEnds ws f).idxOf e < (srcEnds ws g).length := hl ▸ List.idxOf_lt_length_of_mem ht
          rw [List.getElem?_eq_getElem hi] at hm
          exact Option.some_ne_none _ hm
        · intro hs
          by_cases ht : e ∈ tgtEnds ws f
          · simp only [ht, ↓reduceIte] at hm
            have hi : (tgtEnds ws f).idxOf e < (srcEnds ws g).length := hl ▸ List.idxOf_lt_length_of_mem ht
            rw [List.getElem?_eq_getElem hi] at hm
            exact Option.some_ne_none _ hm
          · simp only [ht, hs, ↓reduceIte] at hm
            have hi : (srcEnds ws g).idxOf e < (tgtEnds ws f).length := hl.symm ▸ List.idxOf_lt_length_of_mem hs
            rw [List.getElem?_eq_getElem hi] at hm
            exact Option.some_ne_none _ hm
      rcases mem_positions_append ws (Or.inl hx) with hxf | hxg
      · rcases free_cases f hTy.1 e hxf hf with h | h | ⟨c, hc, h⟩
        · exact Or.inl (by simpa [srcEnds, srcPos] using h)
        · exact absurd h hmid.1
        · exact Or.inr (Or.inr ⟨c, List.mem_append_left _ hc, h⟩)
      · rcases free_cases g hTy.2.1 e hxg hg with h | h | ⟨c, hc, h⟩
        · exact absurd h hmid.2
        · exact Or.inr (Or.inl (by simpa [tgtEnds, tgtPos] using h))
        · exact Or.inr (Or.inr ⟨c, List.mem_append_right _ hc, h⟩)
  | .tensor f g, hTy, e, hx, hfree => by
      simp only [joinPartner, orElse_eq_none'] at hfree
      obtain ⟨hf, hg⟩ := hfree
      rcases mem_positions_append ws (Or.inr hx) with hxf | hxg
      · rcases free_cases f hTy.1 e hxf hf with h | h | ⟨c, hc, h⟩
        · exact Or.inl (by simp [srcEnds, srcPos] at h ⊢; exact Or.inl h)
        · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos] at h ⊢; exact Or.inl h))
        · exact Or.inr (Or.inr ⟨c, List.mem_append_left _ hc, h⟩)
      · rcases free_cases g hTy.2 e hxg hg with h | h | ⟨c, hc, h⟩
        · exact Or.inl (by simp [srcEnds, srcPos] at h ⊢; exact Or.inr h)
        · exact Or.inr (Or.inl (by simp [tgtEnds, tgtPos] at h ⊢; exact Or.inr h))
        · exact Or.inr (Or.inr ⟨c, List.mem_append_right _ hc, h⟩)

end Expr

end SymPlGH.Record.Direct
