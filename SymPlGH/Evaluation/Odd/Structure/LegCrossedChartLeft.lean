module

public import SymPlGH.Evaluation.Odd.Chains.EndPairMid
public import SymPlGH.Evaluation.Odd.Structure.BalancedPointComm

/-!
# The crossed law of the legs on the left, and the host crossed identity from the left (Lemma 15.17)

Lemma 15.17 (the left action against the right action converted by the passage).

For `E = M ⊗ Mᵛ` with its unit law, the left action of `E` on `M` is faithful (`EndAlgebra.leftAct_cancel`): a map
into `E` is recovered from its action by inserting the unit on the right. So a crossed law of two legs stated through
the left action on `M` (two successive actions) is a crossed law in `E` (`EndAlgebra.crossed_of_leftAct`); precomposed
with a map `g` of the host along which the passage is natural, it is the crossed law of the legs of the host `g` reads
(`EndAlgebra.crossed_of_leftAct_along`).

The two-leg crossed identity of a host with a unit first leg entering from the left (`legHostInside_unitLeft_leg`)
needs the crossed law only up to the second leg of `s` the passage lands in: when the passage turns the second leg `κ`
into another leg `κ'` on the same object, and `s` reads the same through `κ'` and `κ`. Transparency of `s` for a
passage survives a projection of the second leg that fixes `s` (`transparent_of_range_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

section Leg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E X Y H : C} {mE : E ⊗ E ⟶ E}

end Leg

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- The product of `E` is the left action on the first factor. -/
theorem mul_eq_leftAct : A.mul = (α_ (A.M ⊗ A.Md) A.M A.Md).inv ≫ (A.leftAct ▷ A.Md) := by
  unfold EndAlgebra.mul EndAlgebra.leftAct
  monoidal

/-- **A map into `E` is recovered from its left action on `M`** by inserting the unit on the right. -/
theorem eq_unit_leftAct (hu : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md))
    {Z : C} (e : Z ⟶ A.M ⊗ A.Md) :
    e = (ρ_ Z).inv ≫ (Z ◁ A.unit) ≫ (α_ Z A.M A.Md).inv ≫ (((e ▷ A.M) ≫ A.leftAct) ▷ A.Md) := by
  rw [MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.associator_inv_naturality_left_assoc,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
    ← mul_eq_leftAct, hu, Category.comp_id]

/-- **The left action of `E` on `M` is faithful.** -/
theorem leftAct_cancel (hu : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md))
    {Z : C} {e e' : Z ⟶ A.M ⊗ A.Md} (h : (e ▷ A.M) ≫ A.leftAct = (e' ▷ A.M) ≫ A.leftAct) : e = e' := by
  rw [eq_unit_leftAct A hu e, eq_unit_leftAct A hu e', h]

/-- **A crossed law through the left action on `M` is a crossed law in `E`** (Lemma 15.17). -/
theorem crossed_of_leftAct (hu : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md))
    {Y H : C} (κ κ' : Y ⟶ A.M ⊗ A.Md) (F : H ⟶ A.M ⊗ A.Md) (r : H ⊗ Y ⟶ Y ⊗ H)
    (h : (α_ H Y A.M).hom ≫ (H ◁ ((κ ▷ A.M) ≫ A.leftAct)) ≫ (F ▷ A.M) ≫ A.leftAct =
      (r ▷ A.M) ≫ (α_ Y H A.M).hom ≫ (Y ◁ ((F ▷ A.M) ≫ A.leftAct)) ≫ (κ' ▷ A.M) ≫ A.leftAct) :
    (F ⊗ₘ κ) ≫ A.mul = r ≫ (κ' ⊗ₘ F) ≫ A.mul := by
  refine leftAct_cancel A hu ?_
  rw [← Structure.leftAct_two A.leftAct_mul F κ, MonoidalCategory.comp_whiskerRight, Category.assoc,
    ← Structure.leftAct_two A.leftAct_mul κ' F]
  exact h

/-- **The crossed law of the legs a host reads through `g`, on the left** (Lemma 15.17): a crossed law
through the left action on `M` for a leg `F` on `H`, precomposed with `g : D ⟶ H` along which the passage is natural
(`(g ▷ Y) r = rD (Y ◁ g)`), is the crossed law in `E` of the leg `g F` with the passage `rD`. -/
theorem crossed_of_leftAct_along
    (hu : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md))
    {Y H D : C} (κ κ' : Y ⟶ A.M ⊗ A.Md) (F : H ⟶ A.M ⊗ A.Md) (r : H ⊗ Y ⟶ Y ⊗ H) (g : D ⟶ H)
    (rD : D ⊗ Y ⟶ Y ⊗ D) (hg : (g ▷ Y) ≫ r = rD ≫ (Y ◁ g))
    (h : (α_ H Y A.M).hom ≫ (H ◁ ((κ ▷ A.M) ≫ A.leftAct)) ≫ (F ▷ A.M) ≫ A.leftAct =
      (r ▷ A.M) ≫ (α_ Y H A.M).hom ≫ (Y ◁ ((F ▷ A.M) ≫ A.leftAct)) ≫ (κ' ▷ A.M) ≫ A.leftAct) :
    ((g ≫ F) ⊗ₘ κ) ≫ A.mul = rD ≫ (κ' ⊗ₘ (g ≫ F)) ≫ A.mul := by
  have e := crossed_of_leftAct A hu κ κ' F r h
  have l : ((g ≫ F) ⊗ₘ κ) = (g ▷ Y) ≫ (F ⊗ₘ κ) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
  have rr : (κ' ⊗ₘ (g ≫ F)) = (Y ◁ g) ≫ (κ' ⊗ₘ F) := by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [l, rr, Category.assoc, e, ← Category.assoc, hg]
  simp only [Category.assoc]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
