module

public import SymPlGH.Evaluation.Odd.Chains.RightActCompress
public import SymPlGH.Evaluation.Odd.Chains.BlockActRightLeg
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The caps of the middle pair on the words of the wire are the actions of `W Wᵛ` (Section 15)

Section 15 (the C-legs act through the middle pair by the right action on `Sᵛ` and the left
action on `S`).

For the words of the wire of a chain datum (the letters `W`, `Wᵛ` closed by the unit), the realized one-letter words
`[b]` and the cap `ev = cup^*` of `Wᵛ` with `W`:

* `ChainData.wireLeftCap_read`: the realized words `W Wᵛ W` followed by the cap of their last two letters and the
  return to the one-letter word `W` is `dualLeftAct ev` between the unitors;
* `ChainData.wireRightCap_read`: the realized words `Wᵛ W Wᵛ` followed by the cap of their first two letters and the
  return to `Wᵛ` is `dualRightAct ev` between the unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The realization of the one-letter word `[b]` closed by the unit. -/
abbrev wireOne (b : Bool) : D.letter b ⊗ 𝟙_ C ⟶ D.wordObj [b] :=
  ((ρ_ (D.letter b)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (D.appendIso [b] []).inv

/-- The inverse of the realization of the one-letter word `[b]`. -/
abbrev wireOneInv (b : Bool) : D.wordObj [b] ⟶ D.letter b ⊗ 𝟙_ C :=
  (D.appendIso [b] []).hom ≫ ((ρ_ (D.letter b)).hom ⊗ₘ 𝟙 (𝟙_ C))

/-- The one-letter comparison of the wire followed by its inverse is the identity. -/
theorem wireOne_inv (b : Bool) : D.wireOne b ≫ D.wireOneInv b = 𝟙 _ := by
  dsimp only [wireOne, wireOneInv, appendIso, appendHom, appendInv, wordObj, List.cons_append, List.nil_append]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- **The left cap of the middle pair on the words of the wire** is `dualLeftAct ev` between the unitors. -/
theorem wireLeftCap_read (ev : D.Wd ⊗ D.W ⟶ 𝟙_ C) (h₁ : ([false] ++ [true]) ++ [false] = [false] ++ [true, false])
    (h₂ : [false] ++ [] = [false]) :
    (((ρ_ D.W).inv ⊗ₘ (ρ_ D.Wd).inv) ▷ (D.W ⊗ 𝟙_ C)) ≫
        (((((D.wireOne false ⊗ₘ D.wireOne true) ≫ (D.appendIso [false] [true]).inv) ⊗ₘ D.wireOne false) ≫
          (D.appendIso ([false] ++ [true]) [false]).inv) ≫ (eqToHom (congrArg D.wordObj h₁) ≫
        (((D.appendIso [false] [true, false]).hom ≫
          (𝟙 (D.wordObj [false]) ⊗ₘ ((D.Wd ◁ (ρ_ D.W).hom) ≫ ev : D.wordObj [true, false] ⟶ D.wordObj [])) ≫
            (D.appendIso [false] []).inv) ≫ (eqToHom (congrArg D.wordObj h₂) ≫ D.wireOneInv false)))) =
      ((D.W ⊗ D.Wd) ◁ (ρ_ D.W).hom) ≫ dualLeftAct ev ≫ (ρ_ D.W).inv := by
  rw [show eqToHom (congrArg D.wordObj h₁) = 𝟙 _ from rfl, show eqToHom (congrArg D.wordObj h₂) = 𝟙 _ from rfl,
    Category.id_comp, Category.id_comp]
  dsimp only [wireOne, wireOneInv, appendIso, appendHom, appendInv, letter, wordObj, List.cons_append,
    List.nil_append, List.append_nil]
  simp only [dualLeftAct, MonoidalCategory.tensorHom_def]
  monoidal

/-- **The right cap of the middle pair on the words of the wire** is `dualRightAct ev` between the unitors. -/
theorem wireRightCap_read (ev : D.Wd ⊗ D.W ⟶ 𝟙_ C) (h₁ : [true] ++ ([false] ++ [true]) = [true, false] ++ [true])
    (h₂ : [] ++ [true] = [true]) :
    ((D.Wd ⊗ 𝟙_ C) ◁ ((ρ_ D.W).inv ⊗ₘ (ρ_ D.Wd).inv)) ≫
        (((D.wireOne true ⊗ₘ ((D.wireOne false ⊗ₘ D.wireOne true) ≫ (D.appendIso [false] [true]).inv)) ≫
          (D.appendIso [true] ([false] ++ [true])).inv) ≫ (eqToHom (congrArg D.wordObj h₁) ≫
        (((D.appendIso [true, false] [true]).hom ≫
          (((D.Wd ◁ (ρ_ D.W).hom) ≫ ev : D.wordObj [true, false] ⟶ D.wordObj []) ⊗ₘ 𝟙 (D.wordObj [true])) ≫
            (D.appendIso [] [true]).inv) ≫ (eqToHom (congrArg D.wordObj h₂) ≫ D.wireOneInv true)))) =
      ((ρ_ D.Wd).hom ▷ (D.W ⊗ D.Wd)) ≫ dualRightAct ev ≫ (ρ_ D.Wd).inv := by
  rw [show eqToHom (congrArg D.wordObj h₁) = 𝟙 _ from rfl, show eqToHom (congrArg D.wordObj h₂) = 𝟙 _ from rfl,
    Category.id_comp, Category.id_comp]
  dsimp only [wireOne, wireOneInv, appendIso, appendHom, appendInv, letter, wordObj, List.cons_append,
    List.nil_append, List.append_nil]
  simp only [dualRightAct, MonoidalCategory.tensorHom_def]
  monoidal

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A right action through a scaled chart into the unit-closed letters** is, between the unitors, the right action
of `W Wᵛ` through the chart. -/
theorem chartRightAct_unitors {P W Wd : C} (X : P ⟶ W ⊗ Wd) (Pd : W ⊗ Wd ⟶ (W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C))
    (c : P ⟶ (W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) (κ : ℂ) (hc : c = κ • (X ≫ Pd))
    (act : (Wd ⊗ 𝟙_ C) ⊗ ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) ⟶ Wd ⊗ 𝟙_ C) (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (hK : ((Wd ⊗ 𝟙_ C) ◁ Pd) ≫ act = ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫ (ρ_ Wd).inv) :
    ((ρ_ Wd).inv ▷ P) ≫ (((Wd ⊗ 𝟙_ C) ◁ c) ≫ act) ≫ (ρ_ Wd).hom = (Wd ◁ (κ • X)) ≫ dualRightAct ev := by
  subst hc
  rw [← Linear.smul_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hK, ← MonoidalCategory.whisker_exchange_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id, ← MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

end Generic

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory

end SymPlGH.Evaluation.Odd.Chains
