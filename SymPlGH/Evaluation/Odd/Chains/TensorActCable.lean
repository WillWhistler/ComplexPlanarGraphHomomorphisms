module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMul

/-!
# The turned actions of two strands, nested, are the cable passage followed by a right action (Section 15)

Section 15 (each block passes the letter by its half-passage, then acts on the right),
Section 15 (the passage of the host is the cable of the passages of its two strands, the second passing first).

For two strands `A_t`, `A_f` passing a letter `L` (`P_t`, `P_f`) and acting on it from the right (`act_t`, `act_f`),
the nested turned action `tensorAct (P_t ≫ act_t) (P_f ≫ act_f)` is the cable passage of `A_t ⊗ A_f` through `L`
followed by a right action `ρ` of `A_t ⊗ A_f` (`tensorAct_eq_cable`), when

* the passage of `A_t` through `L ⊗ A_f` is the successive passage (`hten`),
* the passage of `A_t` is natural for the action of `A_f` (the half square `hsq`),
* the passage of `A_t` through `A_f` is inverted by the twist `τ` (`hτ`), and
* `ρ` acts on `τ(b ⊗ a)` as `b` then `a` (`hρ`): the crossed product of the twisted host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The nested turned actions of two strands are the cable passage followed by the passage of the first strand
through the second and the two actions** (Section 15): from the successive passage and the half square
alone. -/
theorem tensorAct_eq_cable_pass {At Af L : C} (PtL : At ⊗ L ⟶ L ⊗ At) (PtLf : At ⊗ (L ⊗ Af) ⟶ (L ⊗ Af) ⊗ At)
    (Ptf : At ⊗ Af ⟶ Af ⊗ At) (PfL : Af ⊗ L ⟶ L ⊗ Af) (actT : L ⊗ At ⟶ L) (actF : L ⊗ Af ⟶ L)
    (hten : PtLf = (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom ≫ (L ◁ Ptf) ≫ (α_ L Af At).inv)
    (hsq : (At ◁ actF) ≫ PtL = PtLf ≫ (actF ▷ At)) :
    tensorAct (PtL ≫ actT) (PfL ≫ actF) =
      ((α_ At Af L).hom ≫ (At ◁ PfL) ≫ (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom) ≫
        ((L ◁ Ptf) ≫ (α_ L Af At).inv ≫ (actF ▷ At) ≫ actT) := by
  unfold tensorAct
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, ← Category.assoc (At ◁ actF), hsq, hten]
  simp only [Category.assoc]

/-- **Two right actions through the cap after a passage are one action of the product of the charts**: for the right
action `f` of `W Wᵛ` on `Wᵛ` through the cap and the product `m` contracting `Wᵛ W`, acting by `c_f` and then by `c_t`
after the passage `σ` is acting by `σ ≫ (c_f ⊗ c_t) ≫ m` (`rightActEv_mul` and the interchange law). -/
theorem act_pair_of_cap {W Wv Af At : C} (σ : At ⊗ Af ⟶ Af ⊗ At) (cf : Af ⟶ W ⊗ Wv) (ct : At ⟶ W ⊗ Wv)
    (ev : Wv ⊗ W ⟶ 𝟙_ C) :
    ((Wv ⊗ 𝟙_ C) ◁ σ) ≫ (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫
        ((((ρ_ Wv).hom ▷ Af) ≫ ((Wv ◁ cf) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv) ▷ At) ≫
        (((ρ_ Wv).hom ▷ At) ≫ ((Wv ◁ ct) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv) =
      ((ρ_ Wv).hom ▷ (At ⊗ Af)) ≫
        (Wv ◁ (σ ≫ (cf ⊗ₘ ct) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫
          (W ◁ (λ_ Wv).hom)))) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ (ρ_ Wv).inv := by
  have hm := rightActEv_mul ev
  set f : Wv ⊗ (W ⊗ Wv) ⟶ Wv := (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom with hf
  set m : (W ⊗ Wv) ⊗ (W ⊗ Wv) ⟶ W ⊗ Wv :=
    (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) with hmdef
  have hx : (Wv ◁ ((W ⊗ Wv) ◁ ct)) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫ (f ▷ (W ⊗ Wv)) =
      (α_ Wv (W ⊗ Wv) At).inv ≫ (f ▷ At) ≫ (Wv ◁ ct) := by
    rw [associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange]
  calc _ = ((Wv ⊗ 𝟙_ C) ◁ σ) ≫ (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫ ((((ρ_ Wv).hom ▷ Af) ≫ (Wv ◁ cf) ≫ f) ▷ At) ≫
          (Wv ◁ ct) ≫ f ≫ (ρ_ Wv).inv := by
        simp only [hf]
        monoidal
    _ = ((ρ_ Wv).hom ▷ (At ⊗ Af)) ≫ (Wv ◁ σ) ≫ (Wv ◁ (cf ▷ At)) ≫
          ((Wv ◁ ((W ⊗ Wv) ◁ ct)) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫ (f ▷ (W ⊗ Wv))) ≫ f ≫ (ρ_ Wv).inv := by
        rw [hx]
        monoidal
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← reassoc_of% hm]
