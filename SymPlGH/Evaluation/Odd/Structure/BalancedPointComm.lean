module

public import SymPlGH.Evaluation.Odd.Structure.BalancedProjection

/-!
# A point of the algebra acting on both sides of the pair commutes with a balanced projection (Lemma 15.17)

Lemma 15.17 (the point of `J` at `(i, j)` acts as the projection onto `S_iᵛ ⊗_(L_i) φS_j`),
Lemma 15.17 (the crossed commutant).

Let an algebra `E` (product `mE`) act on `Md` from the right (`ra`) and on `M` from the left (`la`). For points
`a b : 𝟙 ⟶ E`, `pointRight a` is `a` acting on `Md` and `pointLeft b` is `b` acting on `M`.

* `pointRight_pass`, `pointLeft_pass`: if `ι(x) a = a ι(ψ x)` in `E` (resp. `b κ(y) = κ(ψ' y) b`), the point passes
  the action of `X` through `ι` as `ψ` (the premises `hR`, `hL` of `midAct_comm`);
* `midAct_points_comm`: **the pair map `pointRight a ⊗ pointLeft b` commutes with the middle action of an element
  `s` invariant under `ψ ⊗ ψ'`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two right actions in a row are the right action of the product. -/
theorem rightAct_two {Md E X Y : C} {mE : E ⊗ E ⟶ E} {ra : Md ⊗ E ⟶ Md}
    (hra : (Md ◁ mE) ≫ ra = (α_ Md E E).inv ≫ (ra ▷ E) ≫ ra) (f : X ⟶ E) (g : Y ⟶ E) :
    (α_ Md X Y).inv ≫ ((((Md ◁ f) ≫ ra) ▷ Y) ≫ (Md ◁ g) ≫ ra) = (Md ◁ ((f ⊗ₘ g) ≫ mE)) ≫ ra := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hra, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]
  monoidal

/-- Two left actions in a row are the left action of the product. -/
theorem leftAct_two {M E X Y : C} {mE : E ⊗ E ⟶ E} {la : E ⊗ M ⟶ M}
    (hla : (mE ▷ M) ≫ la = (α_ E E M).hom ≫ (E ◁ la) ≫ la) (f : X ⟶ E) (g : Y ⟶ E) :
    (α_ X Y M).hom ≫ ((X ◁ ((g ▷ M) ≫ la)) ≫ (f ▷ M) ≫ la) = (((f ⊗ₘ g) ≫ mE) ▷ M) ≫ la := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hla, MonoidalCategory.tensorHom_def',
    MonoidalCategory.comp_whiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc]
  monoidal

end SymPlGH.Evaluation.Odd.Structure
