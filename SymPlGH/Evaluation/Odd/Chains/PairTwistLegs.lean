module

public import SymPlGH.Evaluation.Odd.Chains.PairTwist

/-!
# The two unit legs of a twisted pair product (Lemma 15.17)

Lemma 15.17 (the pair product of
the pair through the crossing).

For a host `B` with unit `b` crossing `A` unitally, the first unit leg `x ↦ x ⊗ b` (`firstLegIn`) carries the product
of `A` to the twisted pair product (`twisted_first_leg`), and likewise the second leg `x ↦ a ⊗ x` (`secondLegIn`,
`twisted_second_leg`); a compressed leg keeps this (`cut_leg_mul`) and the host product retracts the first leg
(`first_leg_retract`). For a braided host: `first_leg_pairMul`, `second_leg_pairMul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C}

/-- The map `A ⟶ A ⊗ B` inserting the state `b` on the right. -/
def firstLegIn (A : C) (b : 𝟙_ C ⟶ B) := (ρ_ A).inv ≫ (A ◁ b)
/-- The map `B ⟶ A ⊗ B` inserting the state `a` on the left. -/
def secondLegIn (B : C) (a : 𝟙_ C ⟶ A) := (λ_ B).inv ≫ (a ▷ B)

set_option maxHeartbeats 1200000 in
/-- On the first leg, the twisted product is the multiplication of `A`, given the unit and twist
    conditions on `b`. -/
theorem twisted_first_leg (τ : B ⊗ A ⟶ A ⊗ B)
    (m : A ⊗ A ⟶ A) (n : B ⊗ B ⟶ B) (b : 𝟙_ C ⟶ B)
    (hb : (λ_ B).inv ≫ (b ▷ B) ≫ n = 𝟙 B)
    (hp : (λ_ A).inv ≫ (b ▷ A) ≫ τ = (ρ_ A).inv ≫ (A ◁ b)) :
    (firstLegIn A b ⊗ₘ firstLegIn A b) ≫ twist A B τ ≫ (m ⊗ₘ n) =
      m ≫ firstLegIn A b := by
  unfold firstLegIn
  calc
    _ = ((ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ b)) ⊗≫
        (A ◁ ((λ_ A).inv ≫ (b ▷ A) ≫ τ)) ▷ B ⊗≫ (m ⊗ₘ n) := by
          unfold twist
          simp only [MonoidalCategory.tensorHom_def']
          monoidal
    _ = ((ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ b)) ≫ (m ⊗ₘ ((λ_ B).inv ≫ (b ▷ B) ≫ n)) := by
          rw [hp]
          simp only [MonoidalCategory.tensorHom_def']
          monoidal
    _ = _ := by
          rw [hb, tensorHom_id, Category.assoc, ← MonoidalCategory.tensorHom_def',
            MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc]


set_option maxHeartbeats 1200000 in
/-- On the second leg, the twisted product is the multiplication of `B`, given the unit and twist
    conditions on `a`. -/
theorem twisted_second_leg (τ : B ⊗ A ⟶ A ⊗ B)
    (m : A ⊗ A ⟶ A) (n : B ⊗ B ⟶ B) (a : 𝟙_ C ⟶ A)
    (ha : (ρ_ A).inv ≫ (A ◁ a) ≫ m = 𝟙 A)
    (hp : (ρ_ B).inv ≫ (B ◁ a) ≫ τ = (λ_ B).inv ≫ (a ▷ B)) :
    (secondLegIn B a ⊗ₘ secondLegIn B a) ≫ twist A B τ ≫ (m ⊗ₘ n) =
      n ≫ secondLegIn B a := by
  unfold secondLegIn
  calc
    _ = ((λ_ (B ⊗ B)).inv ≫ (a ▷ (B ⊗ B))) ⊗≫
        (A ◁ ((ρ_ B).inv ≫ (B ◁ a) ≫ τ)) ▷ B ⊗≫ (m ⊗ₘ n) := by
          unfold twist
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
    _ = ((λ_ (B ⊗ B)).inv ≫ (a ▷ (B ⊗ B))) ≫ (((ρ_ A).inv ≫ (A ◁ a) ≫ m) ⊗ₘ n) := by
          rw [hp]
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
    _ = _ := by
          rw [ha, id_tensorHom, Category.assoc, ← MonoidalCategory.tensorHom_def,
            MonoidalCategory.tensorHom_def', ← leftUnitor_inv_naturality_assoc]



/-- Matrix-free leg identity: a cut leg `ι ≫ j` carries the multiplication `n` of `Z` to the cut
    multiplication of `B`. -/
theorem cut_leg_mul {Z : C} (ι : Z ⟶ A) (j : A ⟶ B)
    (P : A ⟶ A) (J : B ⟶ B) (n : Z ⊗ Z ⟶ Z) (m : A ⊗ A ⟶ A) (M : B ⊗ B ⟶ B)
    (hι : ι ≫ P = ι) (hJ : j ≫ J = P ≫ j)
    (hj : (j ⊗ₘ j) ≫ M = m ≫ j) (hm : (ι ⊗ₘ ι) ≫ m ≫ P = n ≫ ι) :
    ((ι ≫ j) ⊗ₘ (ι ≫ j)) ≫ (J ⊗ₘ J) ≫ M ≫ J = n ≫ ι ≫ j := by
  have hfix : (ι ≫ j) ≫ J = ι ≫ j := by
    rw [Category.assoc, hJ, ← Category.assoc, hι]
  rw [← Category.assoc, tensorHom_comp_tensorHom, hfix,
    ← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc (j ⊗ₘ j), hj,
    Category.assoc, hJ, ← Category.assoc m P, ← Category.assoc, hm, Category.assoc]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains.BraidedHost
open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  (H : BraidedHost d)

/-- On the first unit leg the pair product is the twisted multiplication `self ≫ mul`
    Lemma 15.17. -/
theorem first_leg_pairMul :
    (firstLegIn H.obj H.unit ⊗ₘ firstLegIn H.obj H.unit) ≫ H.pairMul =
      (H.self.map ≫ H.mul) ≫ firstLegIn H.obj H.unit := by
  rw [← H.revOp_mul]
  exact twisted_first_leg H.self.map H.revOp.mul H.mul H.unit H.unit_mul H.pair_twist.unitL

/-- On the second unit leg the pair product is the multiplication of the host
    Lemma 15.17. -/
theorem second_leg_pairMul :
    (secondLegIn H.obj H.unit ⊗ₘ secondLegIn H.obj H.unit) ≫ H.pairMul =
      H.mul ≫ secondLegIn H.obj H.unit :=
  twisted_second_leg H.self.map H.revOp.mul H.mul H.unit H.revOp.mul_unit H.pair_twist.unit_r'

end SymPlGH.Evaluation.Odd.Chains.BraidedHost
