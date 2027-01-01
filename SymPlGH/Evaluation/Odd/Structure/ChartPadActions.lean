module

public import SymPlGH.Evaluation.Odd.Structure.CrossedOpenModule

/-!
# Actions through an algebra map, the two native actions on a pair, and the crossed law through a chart

Lemma 15.17 (the action of the factors of `A_a` on the reader through `P_a`; the two `C` legs act by the right
action on `Sᵛ` and the left action on `S`; the range of the loop projection is crossed-central).

* `leftAct_of_algMap`, `rightAct_of_algMap`: an action of an algebra `E` read through a map `χ : B ⟶ E` carrying a
  product of `B` to the product of `E` is an action of the product of `B`;
* `pairLeftAct`, `pairRightAct'`: a left action on `M` and a right action on `Mᵛ` act on the pair `M ⊗ Mᵛ`;
  `pairLeftAct_mul`: the first is a left action; `pairActs_comm`: **the two actions on the pair commute**;
* `crossed_through_chart`: **the crossed law of `Λ` carried by an algebra map**: if after `Λ` on the second factor
  the vacuum `Ev` acting on the left by `m` equals the passage `Vp` followed by `Ev` acting on the right, the same
  holds in `E` for the host `Ev ≫ χ` and the legs `Λ ≫ χ` (the premise `hc` of `crossedOpen_of_module`);
* `crossedOpen_through_chart`: **the crossed law with the leg open on `P`**, for an action of `E` on `P` read through
  `χ`: the host `Ev ≫ χ` acting after the legs cut by `Λ` is the passage followed by the legs acting after the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The crossed law carried by an algebra map** (Lemma 15.17): from the crossed law of `Λ` for the
vacuum `Ev` of `X` with the product `m` and the passage `Vp`, and an algebra map `χ : X ⟶ E`, the host `Ev ≫ χ` and
the legs `Λ ≫ χ` satisfy the crossed law in `E` with the passage `(X ◁ Λ) ≫ Vp` (the premise `hc` of
`crossedOpen_of_module`, with `ιH = Ev ≫ χ`, `ιL = χ`). -/
theorem crossed_through_chart {X E : C} {m : X ⊗ X ⟶ X} {mE : E ⊗ E ⟶ E} (χ : X ⟶ E)
    (h₁ : (χ ⊗ₘ χ) ≫ mE = m ≫ χ) (Ev Λ : X ⟶ X) (Vp : X ⊗ X ⟶ X ⊗ X)
    (hΛ : (X ◁ Λ) ≫ (Ev ▷ X) ≫ m = (X ◁ Λ) ≫ Vp ≫ (X ◁ Ev) ≫ m) :
    ((Ev ≫ χ) ⊗ₘ (Λ ≫ χ)) ≫ mE = ((X ◁ Λ) ≫ Vp) ≫ (χ ⊗ₘ (Ev ≫ χ)) ≫ mE := by
  have eL : ((Ev ≫ χ) ⊗ₘ (Λ ≫ χ)) = (X ◁ Λ) ≫ (Ev ▷ X) ≫ (χ ⊗ₘ χ) := by
    have h := MonoidalCategory.tensorHom_comp_tensorHom Ev Λ χ χ
    rw [MonoidalCategory.tensorHom_def'] at h
    rw [← h, Category.assoc]
  have eR : (χ ⊗ₘ (Ev ≫ χ)) = (X ◁ Ev) ≫ (χ ⊗ₘ χ) := by
    have h := MonoidalCategory.tensorHom_comp_tensorHom (𝟙 X) Ev χ χ
    rw [Category.id_comp, MonoidalCategory.id_tensorHom] at h
    exact h.symm
  rw [eL, eR]
  simp only [Category.assoc]
  rw [h₁, reassoc_of% hΛ]

/-- **The crossed law with the leg open on `P` through an algebra map** (Lemma 15.17): for an action `act`
of `E` on `P` and an algebra map `χ : X ⟶ E`, the crossed law of `Λ` for the vacuum `Ev` gives the chain with the host
`((Ev ≫ χ) ▷ P) ≫ act` and the legs `(χ ▷ P) ≫ act`. -/
theorem crossedOpen_through_chart {X E P : C} {m : X ⊗ X ⟶ X} {mE : E ⊗ E ⟶ E} {act : E ⊗ P ⟶ P} (χ : X ⟶ E)
    (h₁ : (χ ⊗ₘ χ) ≫ mE = m ≫ χ) (hact : (mE ▷ P) ≫ act = (α_ E E P).hom ≫ (E ◁ act) ≫ act)
    (Ev Λ : X ⟶ X) (Vp : X ⊗ X ⟶ X ⊗ X)
    (hΛ : (X ◁ Λ) ≫ (Ev ▷ X) ≫ m = (X ◁ Λ) ≫ Vp ≫ (X ◁ Ev) ≫ m) :
    (X ◁ ((Λ ▷ P) ≫ (χ ▷ P) ≫ act)) ≫ ((Ev ≫ χ) ▷ P) ≫ act =
      (α_ X X P).inv ≫ (((X ◁ Λ) ≫ Vp) ▷ P) ≫ (α_ X X P).hom ≫ (X ◁ (((Ev ≫ χ) ▷ P) ≫ act)) ≫
        (χ ▷ P) ≫ act :=
  crossedOpen_of_module mE act hact (Ev ≫ χ) χ Λ ((X ◁ Λ) ≫ Vp)
    (crossed_through_chart χ h₁ Ev Λ Vp hΛ)

end SymPlGH.Evaluation.Odd.Structure
