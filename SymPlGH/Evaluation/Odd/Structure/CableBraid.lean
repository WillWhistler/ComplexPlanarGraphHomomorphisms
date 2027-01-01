module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCables

/-!
# Maps passing a cable along a crossing

Lemma 15.17 (the passage of a word through a word, by cabling), Lemma 15.16 (the mixed
braid: the crossing of two whole lifts passes the letters along their passages).

For passages of an object `H`:

* `cab_unit_right`: the cable of a passage with the passage through the unit is the passage followed by the
  projection;
* `cab_natural_of_braid`: a map `P : Y ⊗ A ⟶ A ⊗ Y` supported on a projection `q` of `Y` passes the cable of a
  passage `f` of `H` through `A` and a passage `g` of `H` through `Y` (in both orders), when `g` restricted to the
  range of `q` on either side is a crossing `K` that passes `P` along `f` (the mixed braid relation);
* `cutBy_comm`: the cuts by two commuting endomorphisms of the unit commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braid

variable {H A Y : C}

/-- The cable of a passage with the passage through the unit is the passage followed by the projection. -/
theorem cab_unit_right (f : H ⊗ A ⟶ A ⊗ H) (E : H ⟶ H) :
    cab f ((ρ_ H).hom ≫ E ≫ (λ_ H).inv) = (H ◁ (ρ_ A).hom) ≫ f ≫ (A ◁ E) ≫ ((ρ_ A).inv ▷ H) := by
  unfold cab
  monoidal

/-- **A map supported on a projection passes a cable along a crossing** (the mixed braid relation): if `P` is
supported on `q`, the passage `g` of `H` through `Y` restricted to the range of `q` on either side is `K`, and `K`
passes `P` along the passage `f` of `H` through `A`, then `P` passes the cable of `f` and `g`. -/
theorem cab_natural_of_braid {q : Y ⟶ Y} {f : H ⊗ A ⟶ A ⊗ H} {g K : H ⊗ Y ⟶ Y ⊗ H} {P : Y ⊗ A ⟶ A ⊗ Y}
    (hPin : (q ▷ A) ≫ P = P) (hPout : P ≫ (A ◁ q) = P) (hKl : (H ◁ q) ≫ g = K) (hKr : g ≫ (q ▷ H) = K)
    (hb : (K ▷ A) ≫ (α_ Y H A).hom ≫ (Y ◁ f) ≫ (α_ Y A H).inv ≫ (P ▷ H) ≫ (α_ A Y H).hom =
      (α_ H Y A).hom ≫ (H ◁ P) ≫ (α_ H A Y).inv ≫ (f ▷ Y) ≫ (α_ A H Y).hom ≫ (A ◁ K)) :
    (H ◁ P) ≫ cab f g = cab g f ≫ (P ▷ H) := by
  have hL : (H ◁ P) ≫ cab f g =
      (H ◁ P) ≫ (α_ H A Y).inv ≫ (f ▷ Y) ≫ (α_ A H Y).hom ≫ (A ◁ K) ≫ (α_ A Y H).inv := by
    unfold cab
    calc (H ◁ P) ≫ (α_ H A Y).inv ≫ (f ▷ Y) ≫ (α_ A H Y).hom ≫ (A ◁ g) ≫ (α_ A Y H).inv =
          (H ◁ (P ≫ (A ◁ q))) ≫ (α_ H A Y).inv ≫ (f ▷ Y) ≫ (α_ A H Y).hom ≫ (A ◁ g) ≫ (α_ A Y H).inv := by
            rw [hPout]
      _ = (H ◁ P) ⊗≫ (((H ⊗ A) ◁ q) ≫ (f ▷ Y)) ⊗≫ (A ◁ g) ⊗≫ 𝟙 _ := by monoidal
      _ = (H ◁ P) ⊗≫ ((f ▷ Y) ≫ ((A ⊗ H) ◁ q)) ⊗≫ (A ◁ g) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = (H ◁ P) ⊗≫ (f ▷ Y) ⊗≫ (A ◁ ((H ◁ q) ≫ g)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
            rw [hKl]
            monoidal
  have hR : cab g f ≫ (P ▷ H) = (α_ H Y A).inv ≫ ((K ▷ A) ≫ (α_ Y H A).hom ≫ (Y ◁ f) ≫ (α_ Y A H).inv ≫
      (P ▷ H) ≫ (α_ A Y H).hom) ≫ (α_ A Y H).inv := by
    unfold cab
    simp only [Category.assoc]
    calc (α_ H Y A).inv ≫ (g ▷ A) ≫ (α_ Y H A).hom ≫ (Y ◁ f) ≫ (α_ Y A H).inv ≫ (P ▷ H) =
          (α_ H Y A).inv ≫ (g ▷ A) ≫ (α_ Y H A).hom ≫ (Y ◁ f) ≫ (α_ Y A H).inv ≫ (((q ▷ A) ≫ P) ▷ H) := by
            rw [hPin]
      _ = (α_ H Y A).inv ⊗≫ (g ▷ A) ⊗≫ ((Y ◁ f) ≫ (q ▷ (A ⊗ H))) ⊗≫ (P ▷ H) ⊗≫ 𝟙 _ := by monoidal
      _ = (α_ H Y A).inv ⊗≫ (g ▷ A) ⊗≫ ((q ▷ (H ⊗ A)) ≫ (Y ◁ f)) ⊗≫ (P ▷ H) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = (α_ H Y A).inv ⊗≫ ((g ≫ (q ▷ H)) ▷ A) ⊗≫ (Y ◁ f) ⊗≫ (P ▷ H) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
            rw [hKr]
            monoidal
  rw [hL, hR, hb]
  monoidal

end Braid

section Cuts

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {z z' : 𝟙_ C ⟶ 𝟙_ C}

/-- **The cuts by two commuting endomorphisms of the unit commute.** -/
theorem cutBy_comm (hc : z ≫ z' = z' ≫ z) {X Y : C} (f : X ⟶ Y) :
    cutBy z (cutBy z' f) = cutBy z' (cutBy z f) := by
  unfold cutBy
  rw [Category.assoc, Category.assoc, Chains.unitLeft_comp, Chains.unitLeft_comp, hc]

end Cuts

end SymPlGH.Evaluation.Odd.Structure
