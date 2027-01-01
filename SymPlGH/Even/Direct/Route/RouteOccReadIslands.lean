module

public import SymPlGH.Even.Direct.Route.RouteOccReadText
public import SymPlGH.Even.Direct.Route.RouteTextOccs

/-!
# The owner recipes are read outside their island cores, at the plain caps of the islands

Lemma 14.37, at the recipes of the owners with compiled caps.

An expression without an occurrence that fails to carry positions has the island-aware condition of the occurrences
(`occReadOI_of_occsAll`); so have the compiled caps of the cuts, which hold no occurrence (`occsAll_cutCap`). Inside an
island of an owner recipe the compiled caps are the plain caps (`IslandCapsUncut`), so there the translation with the
compiled caps is the plain translation (`translateRecipeCut_eq_of_allCaps`), and an island whose plain translation is an
island core with independent leg addresses has the condition of the island cores. So a recipe whose islands have plain
translations that are such island cores, whose coupons outside its islands are at labels of no decoder and whose
compiled caps have the condition is `RecipeOI` (`recipeOI_of_islandsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section OccsAll

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **An expression whose occurrences all carry positions has the island-aware condition of the occurrences.** -/
theorem occReadOI_of_occsAll : ∀ c : CExpr S, c.OccsAll (fun k => carries k = true) →
    CExpr.OccReadOI carries island c
  | .occ _, h => h
  | .comp f g, h => occReadOI_comp_of carries island (occReadOI_of_occsAll f h.1) (occReadOI_of_occsAll g h.2)
  | .tensor f g, h => ⟨occReadOI_of_occsAll f h.1, occReadOI_of_occsAll g h.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

/-- **The compiled cap of a cut has the island-aware condition of the occurrences**: it holds no occurrence. -/
theorem occReadOI_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    CExpr.OccReadOI carries island (cutCap (S := S) letter A ts) :=
  occReadOI_of_occsAll carries island _ (occsAll_cutCap letter A ts)

end OccsAll

section Recipes

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (closeL localL stripL leafL : ℕ → Bool)
  (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) (capOf : ℕ → CExpr S)

/-- **A recipe whose islands have plain translations that are island cores with independent leg addresses, whose
coupons outside its islands are at labels of no decoder and whose compiled caps have the island-aware condition is
`RecipeOI`** (Lemma 14.37), when the compiled caps at the cap words `Pc` are the plain caps and the cap
words inside the islands are words `Pc` (`IslandCapsUncut`). -/
theorem recipeOI_of_islandsAt {P : Recipe → Prop} {Pc : ℕ → Prop}
    (hcore : ∀ e, P e → isIslandR closeL e = true →
      IslandCoreCK closeL localL stripL leafL (translateRecipeAt ra (couponExpr NT ws) e))
    (hP : ∀ w, Pc w → capOf w = .cap (ra w, false))
    (hcap : ∀ w, CExpr.OccReadOI carries (isIslandC closeL) (capOf w)) :
    ∀ r : Recipe, Expr.IslandsR closeL P r → IslandCapsUncut closeL Pc r → DecOutR closeL NT r →
      RecipeOI carries (isIslandC closeL) ra (couponExpr NT ws) capOf r
  | .coupon _ _ _, _, _, hd => occReadOI_couponExpr_of carries (isIslandC closeL) NT ws hd _ _
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap w, _, _, _ => hcap w
  | .comp f g, hown, hu, hd => by
      by_cases hi : isIslandR closeL (.comp f g) = true
      · have hk := hcore _ (hown.1 hi) hi
        have he : translateRecipeCut ra (couponExpr NT ws) capOf (.comp f g) =
            translateRecipeAt ra (couponExpr NT ws) (.comp f g) := by
          cases f with
          | coupon l s t =>
              exact translateRecipeCut_eq_of_allCaps (fun _ _ _ => rfl) hP _ ⟨trivial, hu.1 l s t rfl hi⟩
          | _ => exact absurd hi (by simp [isIslandR])
        rw [← he] at hk
        exact Or.inl ⟨isIslandC_of_islandCoreCK hk, occReadS_of_islandCoreCK carries hk⟩
      · have hd' : DecOutR closeL NT f ∧ DecOutR closeL NT g := hd.resolve_left hi
        exact Or.inr ⟨recipeOI_of_islandsAt hcore hP hcap f hown.2.1 hu.2.1 hd'.1,
          recipeOI_of_islandsAt hcore hP hcap g hown.2.2 hu.2.2 hd'.2⟩
  | .tensor f g, hown, hu, hd =>
      ⟨recipeOI_of_islandsAt hcore hP hcap f hown.1 hu.1 hd.1,
        recipeOI_of_islandsAt hcore hP hcap g hown.2 hu.2 hd.2⟩

end Recipes

end SymPlGH.Record.Direct
