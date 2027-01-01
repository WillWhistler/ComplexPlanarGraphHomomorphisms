module

public import SymPlGH.Evaluation.Odd.Chains.PassCloseLeg

/-!
# Transfer, slide and projection for closed legs (Section 15)

Lemma 15.17 (the controlled cup).

In a monoidal category: a map on the second leg of the cup slides into the closing map (`closeLeg_slide`); a closed
leg on a retract `I ≫ T = 1` transfers to the closed leg of the compressed product (`closeLeg_transfer`,
`pass_product_transfer`, `pass_cup_transfer`); a projection of the cup reduces through an idempotent commuting with the
passage (`pass_cut_cup`, `pass_cut_reduce`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Chains
open CategoryTheory MonoidalCategory
open SymPlGH SymPlGH.Decision.Spaces.Pair
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B H L K : C}

/-- A map `f` on the cut side of the closed leg slides to the other side, beside `L`. -/
theorem closeLeg_slide (m : L ⊗ L ⟶ L) (d : 𝟙_ C ⟶ L ⊗ B) (f : B ⟶ K) (g : K ⊗ L ⟶ L) :
    closeLeg m (d ≫ (L ◁ f)) g = closeLeg m d ((f ▷ L) ≫ g) := by
  unfold closeLeg
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    whiskerLeft_comp, Category.assoc]

/-- Transferring the closed leg along an inclusion and a retraction. -/
theorem closeLeg_transfer (I : L ⟶ H) (T : H ⟶ L)
    (m : L ⊗ L ⟶ L) (M : H ⊗ H ⟶ H) (g : B ⊗ L ⟶ L) (G : B ⊗ H ⟶ H)
    (d : 𝟙_ C ⟶ L ⊗ B) (hi : I ≫ T = 𝟙 _)
    (hM : M = (T ⊗ₘ T) ≫ m ≫ I) (hG : G ≫ T = (B ◁ T) ≫ g) :
    closeLeg M (d ≫ (I ▷ B)) G = T ≫ closeLeg m d g ≫ I := by
  have he : (I ⊗ₘ G) ≫ M = (L ◁ ((B ◁ T) ≫ g)) ≫ m ≫ I := by
    rw [hM, tensorHom_comp_tensorHom_assoc, hi, hG, id_tensorHom]
  unfold closeLeg
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← tensorHom_def_assoc, he, whiskerLeft_comp,
    Category.assoc, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- Transferring a passed product along an inclusion and a retraction. -/
theorem pass_product_transfer (I : L ⟶ H) (T : H ⟶ L)
    (m : L ⊗ L ⟶ L) (M : H ⊗ H ⟶ H) (i : B ⟶ L)
    (p : B ⊗ L ⟶ L ⊗ B) (q : B ⊗ H ⟶ H ⊗ B)
    (hi : I ≫ T = 𝟙 _) (hM : M = (T ⊗ₘ T) ≫ m ≫ I)
    (hq : q ≫ (T ▷ B) = (B ◁ T) ≫ p) :
    (q ≫ (H ◁ (i ≫ I)) ≫ M) ≫ T = (B ◁ T) ≫ p ≫ (L ◁ i) ≫ m := by
  have h : (H ◁ (i ≫ I)) ≫ (T ⊗ₘ T) = (T ▷ B) ≫ (L ◁ i) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
        hi, Category.comp_id, MonoidalCategory.tensorHom_def]
  simp only [hM, Category.assoc, hi, Category.comp_id]
  rw [← Category.assoc _ _ m, h, Category.assoc, ← Category.assoc q (T ▷ B), hq]
  simp only [Category.assoc]

/-- A cup included along `I` and cut by `T ≫ j` equals the cup cut by `j` and then included along
    `I`, when `I ≫ T = 𝟙`. -/
theorem pass_cup_transfer (I : L ⟶ H) (T : H ⟶ L) (hi : I ≫ T = 𝟙 _)
    (u : 𝟙_ C ⟶ L ⊗ L) (j : L ⟶ B) :
    (u ≫ (I ⊗ₘ I)) ≫ (H ◁ (T ≫ j)) = (u ≫ (L ◁ j)) ≫ (I ▷ B) := by
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    ← Category.assoc I T, hi, Category.id_comp, tensorHom_def', Category.assoc]


/-- The cut of a passed cup. -/
theorem pass_cut_cup (u : 𝟙_ C ⟶ L ⊗ L) (P F : L ⟶ L) (t : L ⟶ B) (e : B ⟶ B)
    (ht : P ≫ t = t) (hf : F ≫ t = t ≫ e)
    (hP : u ≫ (L ◁ P) = u ≫ (P ⊗ₘ P))
    (hF : (u ≫ (P ⊗ₘ P)) ≫ (L ◁ F) = u ≫ (F ⊗ₘ P)) :
    u ≫ (L ◁ (t ≫ e)) = (u ≫ (F ⊗ₘ P)) ≫ (L ◁ t) := by
  rw [← hF, ← hP, Category.assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    hf, ← Category.assoc P, ht]

/-- The reduction of a passed cut. -/
theorem pass_cut_reduce (m : L ⊗ L ⟶ L) (p : B ⊗ L ⟶ L ⊗ B)
    (u : 𝟙_ C ⟶ L ⊗ L) (w : 𝟙_ C ⟶ L ⊗ L) (j : B ⟶ L) (t : L ⟶ B) (e : B ⟶ B)
    (he : e ≫ e = e) (hp : p ≫ (L ◁ e) = (e ▷ L) ≫ p)
    (hu : u ≫ (L ◁ (t ≫ e)) = w ≫ (L ◁ t)) :
    closeLeg m (u ≫ (L ◁ (t ≫ e))) (p ≫ (L ◁ (e ≫ j)) ≫ m) =
      closeLeg m w (((t ▷ L) ≫ p ≫ (L ◁ j)) ≫ m) := by
  have h : (u ≫ (L ◁ (t ≫ e))) ≫ (L ◁ e) = u ≫ (L ◁ (t ≫ e)) := by
    rw [Category.assoc, ← whiskerLeft_comp, Category.assoc, he]
  rw [whiskerLeft_comp L e j, Category.assoc, ← Category.assoc p, hp, Category.assoc,
    ← closeLeg_slide, h, hu, closeLeg_slide]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Chains
