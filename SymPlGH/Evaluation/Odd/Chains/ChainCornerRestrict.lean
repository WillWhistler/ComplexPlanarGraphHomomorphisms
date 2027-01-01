module

public import SymPlGH.Evaluation.Odd.Chains.ChainLeftHost

/-!
# `b` restricts to the corner algebra from the square on the corner of the wire (in the proof of Lemma 15.16)

See Lemma 15.16.

For an isometry `ιp : Mp → M` (the corner `pWp` of the wire) and the corner algebra `A ⊂ N` through
`i_A`: if `χ`, restricted to `D ⊗ Mp`, satisfies the right `A`-square with a twist `b_A`, if `b` maps
`P ⊗ A` into `A ⊗ P` (`hfac`), and if dictionaries on `A` are determined by their lifts read on
`D ⊗ Mp ⊗ A` (`hunique`, the uniqueness of `b` on `D ⊗ pWp ⊗ A`), then `(1 ⊗ i_A) b = b_A (i_A ⊗ 1)`
(`b_restrict_corner`).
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

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  (Rd : X.RightActionData)

/-- The lift of a dictionary on the corner algebra, read after `χ` on `D ⊗ Mp ⊗ A`. -/
def cornerDictRead {Aobj Mp : C} (iA : Aobj ⟶ Rd.N.obj) (ιp : Mp ⟶ A.M) (β : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P) :
    (X.DF.obj ⊗ Mp) ⊗ Aobj ⟶ A.M ⊗ X.P :=
  (((X.DF.obj ◁ ιp) ≫ X.chiL) ▷ Aobj) ≫ (α_ A.M X.P Aobj).hom ≫ Rd.morita.lift (β ≫ (iA ▷ X.P))

/-- **`b` restricts to the corner algebra** (in the proof of Lemma 15.16): from the right `A`-square of `χ` on the
corner `D ⊗ Mp`, the factorization of `b` on `P ⊗ A` through `A ⊗ P` and the uniqueness of
dictionaries on `A` read on `D ⊗ Mp ⊗ A`. -/
theorem b_restrict_corner {Aobj Mp : C} (iA : Aobj ⟶ Rd.N.obj) (bA : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P)
    (ιp : Mp ⟶ A.M)
    (hsq : (X.DF.obj ◁ ((ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r)) ≫ X.chiL =
      (α_ X.DF.obj Mp Aobj).inv ≫ (((X.DF.obj ◁ ιp) ≫ X.chiL) ▷ Aobj) ≫ (α_ A.M X.P Aobj).hom ≫
        (A.M ◁ bA) ≫ (α_ A.M Aobj X.P).inv ≫ (((A.M ◁ iA) ≫ Rd.r) ▷ X.P))
    (γ : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P) (hfac : (X.P ◁ iA) ≫ Rd.b = γ ≫ (iA ▷ X.P))
    (hunique : ∀ β β' : X.P ⊗ Aobj ⟶ Aobj ⊗ X.P,
      cornerDictRead Rd iA ιp β = cornerDictRead Rd iA ιp β' → β = β') :
    (X.P ◁ iA) ≫ Rd.b = bA ≫ (iA ▷ X.P) := by
  rw [hfac]
  congr 1
  apply hunique
  have ract := Rd.rAct
  unfold RightMorita.RAct at ract
  -- both reads are `(D ◁ (ιp ⊗ 1)(1 ⊗ i_A) r) χ`, transported by the associator
  have e1 : (α_ X.DF.obj Mp Aobj).inv ≫ cornerDictRead Rd iA ιp γ =
      (X.DF.obj ◁ ((ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r)) ≫ X.chiL := by
    unfold cornerDictRead
    rw [← hfac]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    change _ = _ ≫ (X.DF.obj ◁ A.M ◁ iA) ≫ (X.DF.obj ◁ Rd.morita.r) ≫ X.chiL
    rw [ract]
    unfold RightMorita.lift
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_naturality_right_assoc]
    rw [← MonoidalCategory.associator_inv_naturality_middle_assoc]
  have e2 : (α_ X.DF.obj Mp Aobj).inv ≫ cornerDictRead Rd iA ιp bA =
      (X.DF.obj ◁ ((ιp ▷ Aobj) ≫ (A.M ◁ iA) ≫ Rd.r)) ≫ X.chiL := by
    rw [hsq]
    unfold cornerDictRead RightMorita.lift
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
  have := e1.trans e2.symm
  simpa only [Iso.inv_hom_id_assoc, cancel_epi] using this

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
