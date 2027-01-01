module

public import SymPlGH.Even.Direct.Elim.ElimOwnerSides
public import SymPlGH.Even.Direct.Route.RouteTableFlowByKind

/-!
# The targets of the coupons of a recipe typed from the sides of its atoms

Lemmas 14.23 and 14.34, at the typed datum (Lemma 14.37).

When the sides of the atoms of a recipe are typed (`SidesTypedH`), so are the targets of its coupons (`CouponSidesL`):
the target clause of every coupon is kept, the first arm of a tensor product is read at the left lift of the output
word of the second, which is the right lift moved by the output permutation of the second when that permutation is the
permutation of the output word (`couponSidesL_of_sidesTypedH`). Read through the twists of members in a semidirect
product, the members read at the twists of the leaves and frames are the twists of the members read at the leaves and
frames (`couponSidesL_of_sidesTypedH_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Sides

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) (X : CompressedExpansion R₀.signature) (outP : CExpr R₀.signature → H)
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (twm : AccTerm → H)

/-- **The targets of the coupons are typed when the sides of the atoms are**, the output permutations being those of
the output words. -/
theorem couponSidesL_of_sidesTypedH (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      SidesTypedH T lo st tw P X NT ws ra cutsAt segs cw cv twm ρ r offW offV ms →
        CouponSidesL T lo st tw P outP NT ws ra cutsAt segs cw cv twm ρ r offW offV ms
  | _, .coupon _ _ _, _, _, _, h => h.2
  | _, .identity _, _, _, _, _ => trivial
  | _, .cup _, _, _, _, _ => trivial
  | _, .cap _, _, _, _, _ => trivial
  | ρ, .comp f g, offW, offV, ms, h =>
      ⟨couponSidesL_of_sidesTypedH hout ρ f offW offV ms h.1, couponSidesL_of_sidesTypedH hout ρ g _ _ _ h.2⟩
  | ρ, .tensor f g, offW, offV, ms, h => by
      have e : permLift (outP (recipeC NT ws ra cutsAt g)) ρ =
          leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ := by
        rw [hout]
        rfl
      refine ⟨?_, couponSidesL_of_sidesTypedH hout ρ g _ _ _ h.2⟩
      rw [e]
      exact couponSidesL_of_sidesTypedH hout _ f offW offV _ h.1

end Sides

section Right

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) (X : CompressedExpansion R₀.signature) (outP : CExpr R₀.signature → H)
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  {N : Type} [Group N] {φ : H →* MulAut N}

/-- **The targets of the coupons typed under the twists of the members read in a semidirect product**, from the sides
of the atoms typed under the members read at the twists of the leaves and frames. -/
theorem couponSidesL_of_sidesTypedH_right (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (leaf fr : ℕ → N ⋊[φ] H) (ρ : H) (r : Recipe)
    (h : SidesTypedH T lo st tw P X NT ws ra cutsAt segs cw cv
      (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) ρ r 0 0 []) :
    CouponSidesL T lo st tw P outP NT ws ra cutsAt segs cw cv (fun m => (m.eval leaf fr).right) ρ r 0 0 [] := by
  have e : (fun m : AccTerm => (m.eval leaf fr).right) =
      fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right) :=
    funext fun m => AccTerm.eval_monoidHom (SemidirectProduct.rightHom) leaf fr m
  rw [e]
  exact couponSidesL_of_sidesTypedH T lo st tw P X outP NT ws ra cutsAt segs cw cv _ hout ρ r 0 0 [] h

end Right

end SymPlGH.Record.Direct
