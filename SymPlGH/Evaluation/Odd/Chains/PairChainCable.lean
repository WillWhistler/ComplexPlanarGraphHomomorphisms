module

public import SymPlGH.Evaluation.Odd.Chains.BalancedPassage
public import SymPlGH.Evaluation.Odd.Chains.MateCable

/-!
# Maps of a pair passing the cable of the chain (Lemma 15.16)

See Lemma 15.16 (the chain `R` through `W`, the restriction of the composite
passage through `N ⊗ M` to the split range).

* `passCable_pass2`: the cable over a pair of the composite passage through `X ⊗ Z` is the pair passing `X` and
  then `Z`; `passCable_pass2_comm`: a map of the pair passing both cables passes the cable of the composite;
* `passCable_restrictSplit_comm`: a map of the pair passing the cable of `β` passes the cable of its restriction
  to a split range, when `β` commutes with the range projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The cable over a pair of a passage through `X ⊗ Z`**: the pair passes `X`, then `Z`. -/
theorem passCable_pass2 {P X Z : C} (βX : P ⊗ X ⟶ X ⊗ P) (βZ : P ⊗ Z ⟶ Z ⊗ P) :
    passCable (pass2 βX βZ) (pass2 βX βZ) =
      (α_ (P ⊗ P) X Z).inv ≫ (passCable βX βX ▷ Z) ≫ (α_ X (P ⊗ P) Z).hom ≫ (X ◁ passCable βZ βZ) ≫
        (α_ X Z (P ⊗ P)).inv := by
  calc passCable (pass2 βX βZ) (pass2 βX βZ)
      = (α_ P P (X ⊗ Z)).hom ≫ (P ◁ (α_ P X Z).inv) ≫ (P ◁ (βX ▷ Z)) ≫ (P ◁ (α_ X P Z).hom) ≫
          (α_ P X (P ⊗ Z)).inv ≫ ((P ⊗ X) ◁ βZ) ≫ (βX ▷ (Z ⊗ P)) ≫ (α_ X P (Z ⊗ P)).hom ≫
          (X ◁ (α_ P Z P).inv) ≫ (X ◁ (βZ ▷ P)) ≫ (X ◁ (α_ Z P P).hom) ≫ (α_ X Z (P ⊗ P)).inv := by
        unfold passCable pass2
        monoidal
    _ = (α_ P P (X ⊗ Z)).hom ≫ (P ◁ (α_ P X Z).inv) ≫ (P ◁ (βX ▷ Z)) ≫ (P ◁ (α_ X P Z).hom) ≫
          (α_ P X (P ⊗ Z)).inv ≫ (βX ▷ (P ⊗ Z)) ≫ ((X ⊗ P) ◁ βZ) ≫ (α_ X P (Z ⊗ P)).hom ≫
          (X ◁ (α_ P Z P).inv) ≫ (X ◁ (βZ ▷ P)) ≫ (X ◁ (α_ Z P P).hom) ≫ (α_ X Z (P ⊗ P)).inv := by
        rw [whisker_exchange_assoc]
    _ = _ := by
        unfold passCable
        monoidal

/-- **A map of the pair passing the cables of `βX` and `βZ` passes the cable of their composite.** -/
theorem passCable_pass2_comm {P X Z : C} (βX : P ⊗ X ⟶ X ⊗ P) (βZ : P ⊗ Z ⟶ Z ⊗ P) {f : P ⊗ P ⟶ P ⊗ P}
    (hX : (f ▷ X) ≫ passCable βX βX = passCable βX βX ≫ (X ◁ f))
    (hZ : (f ▷ Z) ≫ passCable βZ βZ = passCable βZ βZ ≫ (Z ◁ f)) :
    (f ▷ (X ⊗ Z)) ≫ passCable (pass2 βX βZ) (pass2 βX βZ) =
      passCable (pass2 βX βZ) (pass2 βX βZ) ≫ ((X ⊗ Z) ◁ f) := by
  rw [passCable_pass2]
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hX, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hZ,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

end Monoidal

section Restrict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map of the pair passing the cable of `β` passes the cable of its restriction to a split
range**, when `β` commutes with the range projection. -/
theorem passCable_restrictSplit_comm {P W Z : C} (ι : W ⟶ Z) (β : P ⊗ Z ⟶ Z ⊗ P)
    (iso : ι ≫ d.adjoint ι = 𝟙 W) (comm : (P ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ P))
    {f : P ⊗ P ⟶ P ⊗ P} (h : (f ▷ Z) ≫ passCable β β = passCable β β ≫ (Z ◁ f)) :
    (f ▷ W) ≫ passCable (restrictSplit d ι β) (restrictSplit d ι β) =
      passCable (restrictSplit d ι β) (restrictSplit d ι β) ≫ (W ◁ f) := by
  have e : passCable (restrictSplit d ι β) (restrictSplit d ι β) =
      ((P ⊗ P) ◁ ι) ≫ passCable β β ≫ (d.adjoint ι ▷ (P ⊗ P)) := by
    have key : ((β ≫ ((d.adjoint ι ≫ ι) ▷ P)) ▷ P) ≫ ((d.adjoint ι ▷ P) ▷ P) =
        (β ▷ P) ≫ ((d.adjoint ι ▷ P) ▷ P) := by
      rw [← comp_whiskerRight, Category.assoc, ← comp_whiskerRight (d.adjoint ι ≫ ι) (d.adjoint ι) P,
        Category.assoc, iso, Category.comp_id, comp_whiskerRight]
    calc passCable (restrictSplit d ι β) (restrictSplit d ι β)
        = (α_ P P W).hom ≫ (P ◁ (P ◁ ι)) ≫ (P ◁ β) ≫ (α_ P Z P).inv ≫
            (((P ◁ (d.adjoint ι ≫ ι)) ≫ β) ▷ P) ≫ ((d.adjoint ι ▷ P) ▷ P) ≫ (α_ W P P).hom := by
          unfold passCable restrictSplit
          monoidal
      _ = (α_ P P W).hom ≫ (P ◁ (P ◁ ι)) ≫ (P ◁ β) ≫ (α_ P Z P).inv ≫ (β ▷ P) ≫
            ((d.adjoint ι ▷ P) ▷ P) ≫ (α_ W P P).hom := by
          rw [comm, reassoc_of% key]
      _ = _ := by
          unfold passCable
          monoidal
  rw [e]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% h, whisker_exchange]

end Restrict

end SymPlGH.Evaluation.Odd.Chains
