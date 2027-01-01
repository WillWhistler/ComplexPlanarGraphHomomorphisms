module

public import SymPlGH.Evaluation.Odd.Chains.ModuleCross
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarMap

/-!
# Cancelling a passage against a right action closed by a cup (Section 15)

See Section 15 (the closure of the passed centre: undo the passage by bending the inverse through the cup).

For a right action `r : V ⊗ H ⟶ V` with module law for `m`, a passage natural at `r`, and the slices
`A = p ≫ (1 ⊗ i) ≫ r`, the closure `(A* ⊗ 1) ≫ (1 ⊗ r) ≫ A` is the right action of the closed leg
`(d ⊗ 1) ≫ (1 ⊗ g) ≫ m` (`pass_closeLeg_adj`, with `act_closeLeg`, `closeLeg_formula`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Chains
open CategoryTheory MonoidalCategory
open SymPlGH SymPlGH.Decision.Spaces.Pair
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {B V H : C} (r : V ⊗ H ⟶ V) (m : H ⊗ H ⟶ H)

/-- For an associative right action, acting twice is acting by the product. -/
theorem act_twice (hm : (r ▷ H) ≫ r = (α_ V H H).hom ≫ (V ◁ m) ≫ r)
    {X : C} (f : X ⟶ H) :
    (r ▷ X) ≫ (V ◁ f) ≫ r = (α_ V H X).hom ≫ (V ◁ ((H ◁ f) ≫ m)) ≫ r := by
  simpa only [whiskerLeft_id, Category.id_comp, id_tensorHom] using moduleAct_comp r m hm (𝟙 H) f

/-- The coaction `V ⟶ V ⊗ B` obtained from the state `d` and the right action `r`. -/
def legCoact (d : 𝟙_ C ⟶ H ⊗ B) : V ⟶ V ⊗ B :=
  (ρ_ V).inv ≫ (V ◁ d) ≫ (α_ V H B).inv ≫ (r ▷ B)

/-- The endomorphism of `H` closing the leg of `d` with the multiplication `g`. -/
def closeLeg (m : H ⊗ H ⟶ H) (d : 𝟙_ C ⟶ H ⊗ B) (g : B ⊗ H ⟶ H) : H ⟶ H :=
  (λ_ H).inv ≫ (d ▷ H) ≫ (α_ H B H).hom ≫ (H ◁ g) ≫ m

/-- For an associative right action, acting by the coaction leg and then `g` is acting by the
    closed leg. -/
theorem act_closeLeg (hm : (r ▷ H) ≫ r = (α_ V H H).hom ≫ (V ◁ m) ≫ r)
    (d : 𝟙_ C ⟶ H ⊗ B) (g : B ⊗ H ⟶ H) :
    (legCoact r d ▷ H) ≫ (α_ V B H).hom ≫ (V ◁ g) ≫ r =
    (V ◁ closeLeg m d g) ≫ r := by
  unfold legCoact closeLeg
  rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, act_twice r m hm]
  simp only [whiskerLeft_comp, Category.assoc]
  monoidal

/-- A passage can be cancelled against a right action closed by a cup, under the naturality
    hypotheses. -/
theorem pass_closeLeg (hm : (r ▷ H) ≫ r = (α_ V H H).hom ≫ (V ◁ m) ≫ r)
    (p : B ⊗ V ⟶ V ⊗ B) (c : B ⊗ H ⟶ H ⊗ B) (w : B ⊗ (V ⊗ H) ⟶ (V ⊗ H) ⊗ B)
    (ht : w = (α_ B V H).inv ≫ (p ▷ H) ≫ (α_ V B H).hom ≫ (V ◁ c) ≫ (α_ V H B).inv)
    (hn : (B ◁ r) ≫ p = w ≫ (r ▷ B))
    (i : B ⟶ H) (d : 𝟙_ C ⟶ H ⊗ B) (a : B ⊗ V ⟶ V) (a' : V ⟶ B ⊗ V)
    (ha : a = p ≫ (V ◁ i) ≫ r) (hb : a' ≫ p = legCoact r d) :
    (a' ▷ H) ≫ (α_ B V H).hom ≫ (B ◁ r) ≫ a =
      (V ◁ closeLeg m d (c ≫ (H ◁ i) ≫ m)) ≫ r := by
  rw [ha, ← Category.assoc (B ◁ r), hn, ht]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hb, act_twice r m hm, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, act_closeLeg r m hm]

/-- Closing a leg of an action built from a passage and an inclusion, written out through
    associators. -/
theorem closeLeg_formula (d : 𝟙_ C ⟶ H ⊗ B) (c : B ⊗ H ⟶ H ⊗ B) (i : B ⟶ H)
    (hm : (m ▷ H) ≫ m = (α_ H H H).hom ≫ (H ◁ m) ≫ m) :
    closeLeg m d (c ≫ (H ◁ i) ≫ m) =
      (λ_ H).inv ≫ (d ▷ H) ≫ (α_ H B H).hom ≫ (H ◁ c) ≫ (α_ H H B).inv ≫
      (m ▷ B) ≫ (H ◁ i) ≫ m := by
  unfold closeLeg
  rw [act_twice m m hm, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc]


/-- The coaction leg followed by a map is the coaction leg of the modified cup. -/
theorem legCoact_comp (u : 𝟙_ C ⟶ H ⊗ H) (j : H ⟶ B) :
    legCoact r u ≫ (V ◁ j) = legCoact r (u ≫ (H ◁ j)) := by
  unfold legCoact
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange, associator_inv_naturality_right_assoc]

/-- A passage can be cancelled against a right action closed by a cup: the closed leg of the passed
    action equals the closed leg of the original action. -/
theorem pass_closeLeg_adj [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (D : MonoidalDagger C)
    (hm : (r ▷ H) ≫ r = (α_ V H H).hom ≫ (V ◁ m) ≫ r)
    (p : B ⊗ V ⟶ V ⊗ B) (c : B ⊗ H ⟶ H ⊗ B) (w : B ⊗ (V ⊗ H) ⟶ (V ⊗ H) ⊗ B)
    (ht : w = (α_ B V H).inv ≫ (p ▷ H) ≫ (α_ V B H).hom ≫ (V ◁ c) ≫ (α_ V H B).inv)
    (hn : (B ◁ r) ≫ p = w ≫ (r ▷ B))
    (hp : D.adjoint p ≫ p = 𝟙 _) (i : B ⟶ H) (u : 𝟙_ C ⟶ H ⊗ H)
    (hr : D.adjoint r = legCoact r u) (a : B ⊗ V ⟶ V) (ha : a = p ≫ (V ◁ i) ≫ r) :
    (D.adjoint a ▷ H) ≫ (α_ B V H).hom ≫ (B ◁ r) ≫ a =
      (V ◁ closeLeg m (u ≫ (H ◁ D.adjoint i)) (c ≫ (H ◁ i) ≫ m)) ≫ r := by
  apply pass_closeLeg r m hm p c w ht hn i _ _ _ ha
  rw [ha, D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, hr,
    Category.assoc, hp, Category.comp_id, legCoact_comp]

end SymPlGH.Evaluation.Odd.Chains
