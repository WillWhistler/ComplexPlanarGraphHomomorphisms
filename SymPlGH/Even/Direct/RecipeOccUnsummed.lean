module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.RecipeRunFlow

/-!
# The occurrences of a recipe read no summed input

Lemmas 14.34, 14.36 and 14.37.

A coupon of list `0` of a recipe with an occurrence is compiled to the occurrence or its decoder, both read after the
selection of its input word; so when the readers of the compiled recipe read no summed letter, the input of every
occurrence of the recipe is unsummed (`occInputs_unsummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (sm : Fin R.letters → Bool) (NT : NodeTables R.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **The occurrences of a recipe read no summed input** (Lemmas 14.34, 14.36 and 14.37) when the readers of the
compiled recipe read no summed letter: an occurrence of list `0` is compiled after the selection of its input. -/
theorem occInputs_unsummed : ∀ r : Recipe, CExpr.ReadsUnsummed X ws sm (recipeC NT ws ra cutsAt r) →
    ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ∀ k, NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k →
      ∀ a ∈ R.signature.input k, sm a = false
  | .coupon l s t, h, c, hc, hL, k, hk, a, ha => by
      obtain rfl : c = (l, s, t) := by simpa [recipeTriples] using hc
      have hcE : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
      rw [hcE] at h
      simp only [couponExpr, hL, Bool.false_eq_true, ↓reduceIte, hk] at h
      cases hd : decoderLeg NT ws l (ra t) k with
      | none =>
          rw [hd] at h
          exact h.1 a ha
      | some r =>
          rw [hd] at h
          exact h.1 a ha
  | .identity _, _, c, hc, _, _, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, h, c, hc, hL, k, hk, a, ha => by
      rcases List.mem_append.mp hc with hc | hc
      · exact occInputs_unsummed f h.1 c hc hL k hk a ha
      · exact occInputs_unsummed g h.2.1 c hc hL k hk a ha
  | .tensor f g, h, c, hc, hL, k, hk, a, ha => by
      rcases List.mem_append.mp hc with hc | hc
      · exact occInputs_unsummed f h.1 c hc hL k hk a ha
      · exact occInputs_unsummed g h.2 c hc hL k hk a ha

end SymPlGH.Record.Direct
