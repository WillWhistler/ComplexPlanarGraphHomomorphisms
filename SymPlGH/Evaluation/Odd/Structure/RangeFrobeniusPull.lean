module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# A range Frobenius algebra pulled back along an isometry (Lemma 15.17)

Lemma 15.17 (`J′` on the two host letters, carried to the word of the two total-zero
lifts by `e_w = j J′ jᴴ`).

A range Frobenius algebra `B` on `H` whose range lies in the range of an isometry `V : K ⟶ H` (`B.e Vᴴ V = B.e`,
`Vᴴ V B.e = B.e`) pulls back to a range Frobenius algebra on `K` (`RangeFrobenius.pull`), with the projection
`V B.e Vᴴ`, the product `(V ⊗ V) B.mul Vᴴ` and the unit `B.unit Vᴴ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H K : C} (B : RangeFrobenius D H) (V : K ⟶ H) (hV : V ≫ D.adjoint V = 𝟙 K)
  (h1 : B.e ≫ D.adjoint V ≫ V = B.e) (h2 : D.adjoint V ≫ V ≫ B.e = B.e)

include h1 in
/-- The range multiplication is fixed by the projection of `V`. -/
theorem mul_pullProj : B.mul ≫ D.adjoint V ≫ V = B.mul := by
  rw [← B.mul_proj, Category.assoc, h1]

include h1 in
/-- The range unit is fixed by the projection of `V`. -/
theorem unit_pullProj : B.unit ≫ D.adjoint V ≫ V = B.unit := by
  rw [← B.unit_supp, Category.assoc, h1]

include h2 in
/-- The product absorbs the range projection of the isometry `V` on both inputs. -/
theorem pullProj_tensor_mul : ((D.adjoint V ≫ V) ⊗ₘ (D.adjoint V ≫ V)) ≫ B.mul = B.mul := by
  conv_lhs => rw [← B.tensor_mul]
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.assoc, h2, B.tensor_mul]

include hV h1 h2 in
/-- **A range Frobenius algebra pulled back along an isometry onto a range containing its range.** -/
def pull : RangeFrobenius D K where
  e := V ≫ B.e ≫ D.adjoint V
  e_idem := by
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% B.e_idem]
  e_adj := by
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, B.e_adj, Category.assoc]
  mul := (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V
  mul_supp := by
    have hl : ((V ≫ B.e ≫ D.adjoint V) ⊗ₘ (V ≫ B.e ≫ D.adjoint V)) ≫ (V ⊗ₘ V) ≫ B.mul =
        (V ⊗ₘ V) ≫ B.mul := by
      rw [← Category.assoc, tensorHom_comp_tensorHom]
      simp only [Category.assoc]
      rw [h1, ← tensorHom_comp_tensorHom, Category.assoc, B.tensor_mul]
    simp only [Category.assoc]
    rw [reassoc_of% hl, reassoc_of% (B.mul_pullProj V h1), reassoc_of% B.mul_proj]
  unit := B.unit ≫ D.adjoint V
  unit_supp := by
    simp only [Category.assoc]
    rw [reassoc_of% (B.unit_pullProj V h1), reassoc_of% B.unit_supp]
  mul_assoc := by
    have hL : (((V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) = ((V ⊗ₘ V) ⊗ₘ V) ≫ (B.mul ▷ H) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc,
        B.mul_pullProj V h1, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hR : (K ◁ ((V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V)) ≫ (V ⊗ₘ V) = (V ⊗ₘ (V ⊗ₘ V)) ≫ (H ◁ B.mul) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc,
        B.mul_pullProj V h1, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    calc (((V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V
        = ((V ⊗ₘ V) ⊗ₘ V) ≫ (B.mul ▷ H) ≫ B.mul ≫ D.adjoint V := by rw [reassoc_of% hL]
      _ = ((V ⊗ₘ V) ⊗ₘ V) ≫ (α_ H H H).hom ≫ (H ◁ B.mul) ≫ B.mul ≫ D.adjoint V := by
        rw [reassoc_of% B.mul_assoc]
      _ = (α_ K K K).hom ≫ (V ⊗ₘ (V ⊗ₘ V)) ≫ (H ◁ B.mul) ≫ B.mul ≫ D.adjoint V := by
        rw [associator_naturality_assoc]
      _ = (α_ K K K).hom ≫ (K ◁ ((V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V)) ≫ (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V := by
        rw [reassoc_of% hR]
  unit_mul := by
    have hU : ((B.unit ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) = (𝟙_ C ◁ V) ≫ (B.unit ▷ H) := by
      rw [MonoidalCategory.tensorHom_def V V, ← Category.assoc, ← comp_whiskerRight, Category.assoc,
        B.unit_pullProj V h1, whisker_exchange]
    calc (λ_ K).inv ≫ ((B.unit ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V
        = (λ_ K).inv ≫ (𝟙_ C ◁ V) ≫ (B.unit ▷ H) ≫ B.mul ≫ D.adjoint V := by rw [reassoc_of% hU]
      _ = V ≫ ((λ_ H).inv ≫ (B.unit ▷ H) ≫ B.mul) ≫ D.adjoint V := by
        rw [← leftUnitor_inv_naturality_assoc]; simp only [Category.assoc]
      _ = V ≫ B.e ≫ D.adjoint V := by rw [B.unit_mul]
  mul_unit := by
    have hU : (K ◁ (B.unit ≫ D.adjoint V)) ≫ (V ⊗ₘ V) = (V ▷ 𝟙_ C) ≫ (H ◁ B.unit) := by
      rw [MonoidalCategory.tensorHom_def' V V, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Category.assoc, B.unit_pullProj V h1, ← whisker_exchange]
    calc (ρ_ K).inv ≫ (K ◁ (B.unit ≫ D.adjoint V)) ≫ (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V
        = (ρ_ K).inv ≫ (V ▷ 𝟙_ C) ≫ (H ◁ B.unit) ≫ B.mul ≫ D.adjoint V := by rw [reassoc_of% hU]
      _ = V ≫ ((ρ_ H).inv ≫ (H ◁ B.unit) ≫ B.mul) ≫ D.adjoint V := by
        rw [← rightUnitor_inv_naturality_assoc]; simp only [Category.assoc]
      _ = V ≫ B.e ≫ D.adjoint V := by rw [B.mul_unit]
  special := by
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, DaggerKaroubi.adjoint_tensor D]
    simp only [Category.assoc]
    rw [← Category.assoc (D.adjoint V ⊗ₘ D.adjoint V) (V ⊗ₘ V), tensorHom_comp_tensorHom,
      reassoc_of% (B.pullProj_tensor_mul V h2), reassoc_of% B.special]
  frobenius := by
    have hadj : D.adjoint ((V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V) = V ≫ D.adjoint B.mul ≫ (D.adjoint V ⊗ₘ D.adjoint V) := by
      rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, DaggerKaroubi.adjoint_tensor D, Category.assoc]
    have hwl : (H ◁ (D.adjoint V ≫ V)) ≫ B.mul = B.mul := by
      conv_lhs => rw [← B.tensor_mul]
      rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, h2,
        B.tensor_mul]
    set Vd := D.adjoint V with hVd
    set m := B.mul with hm
    have hVQ : (V ⊗ₘ (Vd ≫ V)) ≫ m = (V ▷ H) ≫ m := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, hwl]
    have e1 : (K ◁ (Vd ⊗ₘ Vd)) ≫ (α_ K K K).inv ≫ ((V ⊗ₘ V) ▷ K) ≫ (m ▷ K) ≫ (Vd ▷ K) =
        (α_ K H H).inv ≫ (((V ▷ H) ≫ m) ▷ H) ≫ (Vd ⊗ₘ Vd) := by
      calc (K ◁ (Vd ⊗ₘ Vd)) ≫ (α_ K K K).inv ≫ ((V ⊗ₘ V) ▷ K) ≫ (m ▷ K) ≫ (Vd ▷ K)
          = (K ◁ (Vd ▷ H)) ≫ (K ◁ (K ◁ Vd)) ≫ (α_ K K K).inv ≫ ((V ⊗ₘ V) ▷ K) ≫ (m ▷ K) ≫ (Vd ▷ K) := by
            rw [MonoidalCategory.tensorHom_def Vd Vd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = (K ◁ (Vd ▷ H)) ≫ (α_ K K H).inv ≫ ((K ⊗ K) ◁ Vd) ≫ ((V ⊗ₘ V) ▷ K) ≫ (m ▷ K) ≫ (Vd ▷ K) := by
            rw [associator_inv_naturality_right_assoc]
        _ = (α_ K H H).inv ≫ ((K ◁ Vd) ▷ H) ≫ ((V ⊗ₘ V) ▷ H) ≫ ((H ⊗ H) ◁ Vd) ≫ (m ▷ K) ≫ (Vd ▷ K) := by
            rw [associator_inv_naturality_middle_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
        _ = (α_ K H H).inv ≫ (((V ⊗ₘ (Vd ≫ V)) ≫ m) ▷ H) ≫ (H ◁ Vd) ≫ (Vd ▷ K) := by
            rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
              ← MonoidalCategory.id_tensorHom K Vd, tensorHom_comp_tensorHom, Category.id_comp]
        _ = (α_ K H H).inv ≫ (((V ▷ H) ≫ m) ▷ H) ≫ (Vd ⊗ₘ Vd) := by
            rw [hVQ, ← MonoidalCategory.tensorHom_def']
    have e2 : (K ◁ V) ≫ (K ◁ D.adjoint m) ≫ (α_ K H H).inv ≫ (((V ▷ H) ≫ m) ▷ H) ≫ (Vd ⊗ₘ Vd) =
        (V ⊗ₘ V) ≫ (H ◁ D.adjoint m) ≫ (α_ H H H).inv ≫ (m ▷ H) ≫ (Vd ⊗ₘ Vd) := by
      rw [comp_whiskerRight]
      simp only [Category.assoc]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← Category.assoc (K ◁ V), ← MonoidalCategory.tensorHom_def']
    calc (K ◁ D.adjoint ((V ⊗ₘ V) ≫ m ≫ Vd)) ≫ (α_ K K K).inv ≫ (((V ⊗ₘ V) ≫ m ≫ Vd) ▷ K)
        = (K ◁ V) ≫ (K ◁ D.adjoint m) ≫ ((K ◁ (Vd ⊗ₘ Vd)) ≫ (α_ K K K).inv ≫ ((V ⊗ₘ V) ▷ K) ≫ (m ▷ K) ≫
            (Vd ▷ K)) := by
          rw [hadj]; simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (V ⊗ₘ V) ≫ ((H ◁ D.adjoint m) ≫ (α_ H H H).inv ≫ (m ▷ H)) ≫ (Vd ⊗ₘ Vd) := by
          rw [e1, e2]; simp only [Category.assoc]
      _ = (V ⊗ₘ V) ≫ m ≫ D.adjoint m ≫ (Vd ⊗ₘ Vd) := by rw [B.frobenius]; simp only [Category.assoc]; rfl
      _ = ((V ⊗ₘ V) ≫ m ≫ Vd) ≫ D.adjoint ((V ⊗ₘ V) ≫ m ≫ Vd) := by
          rw [hadj]; simp only [Category.assoc]; rw [reassoc_of% (B.mul_pullProj V h1)]

/-- The projection of the pulled-back range algebra is `V ≫ e ≫ V†`. -/
theorem pull_e : (B.pull V h1 h2).e = V ≫ B.e ≫ D.adjoint V := rfl

/-- The multiplication of the pulled-back range algebra is `(V ⊗ V) ≫ mul ≫ V†`. -/
theorem pull_mul : (B.pull V h1 h2).mul = (V ⊗ₘ V) ≫ B.mul ≫ D.adjoint V := rfl

/-- The unit of the pulled-back range algebra is `unit ≫ V†`. -/
theorem pull_unit : (B.pull V h1 h2).unit = B.unit ≫ D.adjoint V := rfl

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
