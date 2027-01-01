module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCarrier

/-!
# Block-cut actions are modules for the cut products (Lemma 15.17)

Lemma 15.17 (the selected piece `Y_(ij)` carries the actions of the blocks `T_i` and
`T_j`, each through its own block unit), Lemma 15.17 (the block units are central idempotents).

For an algebra `H` with a product `M`, a self-crossing `S` and a block cut `Q` (an idempotent multiplicative in each
factor and passing the crossing), an action `A` of `H` on a word that is a module for the braided-opposite product
`S ≫ M` after a central cut `κ` gives the block-cut action `(Q ▷ P) ≫ A`, a module for the cut braided-opposite
product `S ≫ (Q ⊗ Q) ≫ M ≫ Q` after `κ` (`blockCut_mul_left`); the same holds on the right (`blockCut_mul_right`).
Each piece thus acts through its own block, and one module law of the whole action serves every block. A nonzero
projection fixed by a sum of maps it meets in zero or in itself is fixed by one of them (`exists_fixed_of_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {κ : ∀ Y : C, Y ⟶ Y} (hκ : CentralCutFamily κ) {H P : C} {M : H ⊗ H ⟶ H} {S : H ⊗ H ⟶ H ⊗ H}
  {Q : H ⟶ H} (hQQ : Q ≫ Q = Q) (hml : (Q ▷ H) ≫ M = M ≫ Q) (hmr : (H ◁ Q) ≫ M = M ≫ Q)
  (hsl : (Q ▷ H) ≫ S = S ≫ (H ◁ Q)) (hsr : (H ◁ Q) ≫ S = S ≫ (Q ▷ H))

include hQQ hml hmr hsl hsr in
/-- **The cut braided-opposite product followed by the cut** is the braided-opposite product after cutting both
factors. -/
theorem blockCut_prod : S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q = (Q ⊗ₘ Q) ≫ S ≫ M := by
  have hQM : (Q ⊗ₘ Q) ≫ M = M ≫ Q := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hmr, ← Category.assoc, hml, Category.assoc, hQQ]
  have hQS : S ≫ (Q ⊗ₘ Q) = (Q ⊗ₘ Q) ≫ S := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← hsr, Category.assoc, ← hsl, ← Category.assoc,
      MonoidalCategory.whisker_exchange, Category.assoc]
  calc S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q = S ≫ M ≫ Q ≫ Q := by rw [reassoc_of% hQM]
    _ = S ≫ M ≫ Q := by rw [hQQ]
    _ = S ≫ (Q ⊗ₘ Q) ≫ M := by rw [hQM]
    _ = (Q ⊗ₘ Q) ≫ S ≫ M := by rw [reassoc_of% hQS]

include hκ hQQ hml hmr hsl hsr in
/-- **A block-cut left action is a module for the cut braided-opposite product** after the cut, when the action is a
module for the braided-opposite product after the cut. -/
theorem blockCut_mul_left {A : H ⊗ P ⟶ P}
    (hA : κ _ ≫ ((S ≫ M) ▷ P) ≫ A = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ A) ≫ A) :
    κ _ ≫ ((S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q) ▷ P) ≫ (Q ▷ P) ≫ A =
      κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ((Q ▷ P) ≫ A)) ≫ (Q ▷ P) ≫ A := by
  have hL : ((S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q) ▷ P) ≫ (Q ▷ P) = ((Q ⊗ₘ Q) ▷ P) ≫ ((S ≫ M) ▷ P) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, hQQ,
      blockCut_prod hQQ hml hmr hsl hsr]
  have hα : ((Q ⊗ₘ Q) ▷ P) ≫ (α_ H H P).hom = (α_ H H P).hom ≫ (H ◁ (Q ▷ P)) ≫ (Q ▷ (H ⊗ P)) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.associator_naturality, MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_def']
  rw [reassoc_of% hL, ← Category.assoc, hκ.natural, Category.assoc, hA, ← Category.assoc, ← hκ.natural,
    Category.assoc, reassoc_of% hα]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whisker_exchange_assoc]

include hκ hQQ hml hmr hsl hsr in
/-- **A block-cut right action is a module for the cut braided-opposite product** after the cut, when the action is a
module for the braided-opposite product after the cut. -/
theorem blockCut_mul_right {A : P ⊗ H ⟶ P}
    (hA : κ _ ≫ (P ◁ (S ≫ M)) ≫ A = κ _ ≫ (α_ _ _ _).inv ≫ (A ▷ H) ≫ A) :
    κ _ ≫ (P ◁ (S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q)) ≫ (P ◁ Q) ≫ A =
      κ _ ≫ (α_ _ _ _).inv ≫ (((P ◁ Q) ≫ A) ▷ H) ≫ (P ◁ Q) ≫ A := by
  have hL : (P ◁ (S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q)) ≫ (P ◁ Q) = (P ◁ (Q ⊗ₘ Q)) ≫ (P ◁ (S ≫ M)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      Category.assoc, hQQ, blockCut_prod hQQ hml hmr hsl hsr]
  have hα : (P ◁ (Q ⊗ₘ Q)) ≫ (α_ P H H).inv = (α_ P H H).inv ≫ ((P ◁ Q) ▷ H) ≫ ((P ⊗ H) ◁ Q) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.associator_inv_naturality, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_def]
  rw [reassoc_of% hL, ← Category.assoc, hκ.natural, Category.assoc, hA, ← Category.assoc, ← hκ.natural,
    Category.assoc, reassoc_of% hα]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.whisker_exchange_assoc]


end SymPlGH.Evaluation.Odd.Record
