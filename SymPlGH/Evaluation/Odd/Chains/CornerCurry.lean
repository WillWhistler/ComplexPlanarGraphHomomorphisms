module

public import SymPlGH.Evaluation.Odd.Chains.ChainLeftHost

/-!
# The curry of a left action on the cut wire (in the proof of Lemma 15.16)

See Lemma 15.16. A left action `λ : A ⊗ M → M` of an object on the cut wire is carried into `E = M Mᵛ` by its
curry `j(λ) = (1_A ⊗ η_E)(λ ⊗ 1_(Mᵛ)) : A → M Mᵛ` (`curryOf`), and acting through `E` gives `λ` back
(`lamOf_curryOf`, by the snake identity of `M`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hs : A.Snake}

/-- **The curry of a left action on `M`** into `E = M Mᵛ`. -/
def curryOf {Aobj : C} (lam : Aobj ⊗ A.M ⟶ A.M) : Aobj ⟶ A.M ⊗ A.Md :=
  (ρ_ Aobj).inv ≫ (Aobj ◁ A.unit) ≫ (α_ Aobj A.M A.Md).inv ≫ (lam ▷ A.Md)

include hs in
/-- **Acting through the curry gives the action back** (the snake identity of `M`). -/
theorem lamOf_curryOf {Aobj : C} (lam : Aobj ⊗ A.M ⟶ A.M) :
    lamOf (curryOf lam) = lam := by
  have h : A.Snake := hs
  unfold Snake at h
  unfold lamOf curryOf wireAct
  calc (((ρ_ Aobj).inv ≫ (Aobj ◁ A.unit) ≫ (α_ Aobj A.M A.Md).inv ≫ (lam ▷ A.Md)) ▷ A.M) ≫
        (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom
      = (Aobj ◁ ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫
          (ρ_ A.M).hom)) ≫ lam := by
        have ex : ((lam ▷ A.Md) ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) =
            (α_ (Aobj ⊗ A.M) A.Md A.M).hom ≫ ((Aobj ⊗ A.M) ◁ A.ev) ≫ (lam ▷ 𝟙_ C) := by
          rw [MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.whisker_exchange]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [reassoc_of% ex]
        monoidal
    _ = lam := by rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
