module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The core coupons of a recipe

Lemma 14.37 (the island cores), Lemma 14.34.

A recipe has its core coupons inside its islands (`Expr.CoreCouponsIn`) when every coupon of a label passing the core
test lies in a subrecipe passing the island test. A recipe without core coupons has this property
(`Expr.coreCouponsIn_of_noCoupon`), so does the recipe of an island owner (`Expr.coreCouponsIn_owner`), and a
respelling keeps it (`Expr.coreCouponsIn_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section CoreCoupons

variable (coreL closeL : ℕ → Bool)

/-- **The core coupons of a recipe lie inside its islands** (Lemma 14.37): every coupon of a label passing the core
test, outside the subrecipes passing the island test, is excluded. -/
def Expr.CoreCouponsIn : Recipe → Prop
  | .coupon l _ _ => coreL l = false
  | .comp f g => isIslandR closeL (.comp f g) = true ∨ (Expr.CoreCouponsIn f ∧ Expr.CoreCouponsIn g)
  | .tensor f g => Expr.CoreCouponsIn f ∧ Expr.CoreCouponsIn g
  | _ => True

variable {coreL closeL}

/-- A recipe without core coupons has its core coupons inside its islands. -/
theorem Expr.coreCouponsIn_of_noCoupon : ∀ {r : Recipe}, NoCloseCoupon coreL r → Expr.CoreCouponsIn coreL closeL r
  | .coupon _ _ _, h => h
  | .comp _ _, h => Or.inr ⟨Expr.coreCouponsIn_of_noCoupon h.1, Expr.coreCouponsIn_of_noCoupon h.2⟩
  | .tensor _ _, h => ⟨Expr.coreCouponsIn_of_noCoupon h.1, Expr.coreCouponsIn_of_noCoupon h.2⟩
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **The recipe of an island owner has its core coupons inside its island**: a recipe without core coupons followed
by a recipe passing the island test. -/
theorem Expr.coreCouponsIn_owner {V e : Recipe} (hV : NoCloseCoupon coreL V) (he : isIslandR closeL e = true) :
    Expr.CoreCouponsIn coreL closeL (.comp V e) := by
  refine Or.inr ⟨Expr.coreCouponsIn_of_noCoupon hV, ?_⟩
  cases e with
  | comp f g => exact Or.inl he
  | _ => simp [isIslandR] at he

variable {ws ws' : WordProgram}

/-- **A respelling keeps the core coupons inside the islands** (the respelling keeps the labels and the shape). -/
theorem Expr.coreCouponsIn_respell :
    ∀ {r r' : Recipe}, Expr.CoreCouponsIn coreL closeL r → Expr.RespellRel ws ws' r r' →
      Expr.CoreCouponsIn coreL closeL r'
  | .coupon _ _ _, r', h, hr => by
      obtain ⟨_, _, rfl, -, -⟩ := respell_coupon_inv hr
      exact h
  | .comp f g, r', h, hr => by
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_comp_inv hr
      rcases h with h | ⟨h₁, h₂⟩
      · exact Or.inl ((isIslandR_respell g g' hf).trans h)
      · exact Or.inr ⟨Expr.coreCouponsIn_respell h₁ hf, Expr.coreCouponsIn_respell h₂ hg⟩
  | .tensor _ _, r', h, hr => by
      obtain ⟨f', g', rfl, hf, hg⟩ := respell_tensor_inv hr
      exact ⟨Expr.coreCouponsIn_respell h.1 hf, Expr.coreCouponsIn_respell h.2 hg⟩
  | .identity _, r', _, hr => by cases r' <;> trivial
  | .cup _, r', _, hr => by cases r' <;> trivial
  | .cap _, r', _, hr => by cases r' <;> trivial

end CoreCoupons

end SymPlGH.Record.Direct
