module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusPull

/-!
# A point of a range Frobenius algebra pulled back along an isometry (Lemma 15.17)

Lemma 15.17 (`J′` on the two host letters, carried to the word of the two total-zero
lifts), Lemma 15.17 (the inclusion of the units of the diagonal ideals is a central idempotent).

For a range Frobenius algebra `B` on `H` pulled back along `V : K ⟶ H` (`RangeFrobenius.pull`) and a point `q` of the
range of `B`, the point `q Vᴴ` of the pulled algebra has left and right products `V L_q Vᴴ`, `V R_q Vᴴ`
(`pull_pointL`, `pull_pointR`). So **the laws of a central idempotent point with a braided commutative ideal pass to the
pulled algebra** (`pull_pointLaws`): support, equal left and right products, idempotence, the square of the left
product fixed by a crossing before the product, and the unit a map out of the point.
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

variable {H K : C} (B : RangeFrobenius D H) (V : K ⟶ H)
  (h1 : B.e ≫ D.adjoint V ≫ V = B.e) (h2 : D.adjoint V ≫ V ≫ B.e = B.e)

/-- The left product by a point, on the carrier of a range Frobenius algebra. -/
def carrierL {X : C} (m : X ⊗ X ⟶ X) (q : 𝟙_ C ⟶ X) : X ⟶ X := (λ_ X).inv ≫ (q ▷ X) ≫ m

/-- The right product by a point, on the carrier of a range Frobenius algebra. -/
def carrierR {X : C} (m : X ⊗ X ⟶ X) (q : 𝟙_ C ⟶ X) : X ⟶ X := (ρ_ X).inv ≫ (X ◁ q) ≫ m

include h1 in
/-- A point fixed by the unit projection is fixed by the range projection of `V`. -/
theorem point_pullProj {q : 𝟙_ C ⟶ H} (hq : q ≫ B.e = q) : q ≫ D.adjoint V ≫ V = q := by
  rw [← hq, Category.assoc, h1]

include h1 in
/-- **The left product by the pulled point is `V L_q Vᴴ`.** -/
theorem pull_pointL {q : 𝟙_ C ⟶ H} (hq : q ≫ B.e = q) :
    carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V) = V ≫ carrierL B.mul q ≫ D.adjoint V := by
  unfold carrierL
  rw [pull_mul]
  have e1 : ((q ≫ D.adjoint V) ▷ K) ≫ (V ⊗ₘ V) = (q ▷ K) ≫ (H ◁ V) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, B.point_pullProj V h1 hq,
      Category.id_comp, MonoidalCategory.tensorHom_def]
  rw [reassoc_of% e1, ← whisker_exchange_assoc, ← Category.assoc ((λ_ K).inv), ← leftUnitor_inv_naturality]
  simp only [Category.assoc]

include h1 in
/-- **The right product by the pulled point is `V R_q Vᴴ`.** -/
theorem pull_pointR {q : 𝟙_ C ⟶ H} (hq : q ≫ B.e = q) :
    carrierR (B.pull V h1 h2).mul (q ≫ D.adjoint V) = V ≫ carrierR B.mul q ≫ D.adjoint V := by
  unfold carrierR
  rw [pull_mul]
  have e1 : (K ◁ (q ≫ D.adjoint V)) ≫ (V ⊗ₘ V) = (K ◁ q) ≫ (V ▷ H) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, B.point_pullProj V h1 hq,
      Category.id_comp, MonoidalCategory.tensorHom_def']
  rw [reassoc_of% e1, whisker_exchange_assoc, ← Category.assoc ((ρ_ K).inv), ← rightUnitor_inv_naturality]
  simp only [Category.assoc]

include h1 in
/-- The left carrier of a point is fixed by the range projection of `V`. -/
theorem carrierL_pullProj (q : 𝟙_ C ⟶ H) : carrierL B.mul q ≫ D.adjoint V ≫ V = carrierL B.mul q := by
  unfold carrierL
  simp only [Category.assoc]
  rw [B.mul_pullProj V h1]

include h1 in
/-- **The laws of a central idempotent point with a braided commutative ideal pass to the pulled algebra.** -/
theorem pull_pointLaws {q : 𝟙_ C ⟶ H} (hq : q ≫ B.e = q) (hc : carrierL B.mul q = carrierR B.mul q)
    (hxx : q ≫ carrierL B.mul q = q) (Xk : K ⊗ K ⟶ K ⊗ K)
    (hcomm : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ ((D.adjoint V ⊗ₘ D.adjoint V) ≫ Xk ≫ (V ⊗ₘ V)) ≫ B.mul =
      (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ B.mul)
    (s : H ⟶ H) (hunit : B.unit = q ≫ s) :
    (q ≫ D.adjoint V) ≫ (B.pull V h1 h2).e = q ≫ D.adjoint V ∧
      carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V) = carrierR (B.pull V h1 h2).mul (q ≫ D.adjoint V) ∧
      (q ≫ D.adjoint V) ≫ carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V) = q ≫ D.adjoint V ∧
      (carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V) ⊗ₘ carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V)) ≫
          Xk ≫ (B.pull V h1 h2).mul =
        (carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V) ⊗ₘ carrierL (B.pull V h1 h2).mul (q ≫ D.adjoint V)) ≫
          (B.pull V h1 h2).mul ∧
      (B.pull V h1 h2).unit = (q ≫ D.adjoint V) ≫ (V ≫ s ≫ D.adjoint V) := by
  have hL := B.pull_pointL V h1 h2 hq
  have hR := B.pull_pointR V h1 h2 hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pull_e, Category.assoc, reassoc_of% (B.point_pullProj V h1 hq), reassoc_of% hq]
  · rw [hL, hR, hc]
  · rw [hL, Category.assoc, reassoc_of% (B.point_pullProj V h1 hq), reassoc_of% hxx]
  · rw [hL, pull_mul]
    have e2 : ((V ≫ carrierL B.mul q ≫ D.adjoint V) ⊗ₘ (V ≫ carrierL B.mul q ≫ D.adjoint V)) =
        (V ⊗ₘ V) ≫ (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ (D.adjoint V ⊗ₘ D.adjoint V) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    have e3 : (carrierL B.mul q ⊗ₘ carrierL B.mul q) ≫ ((D.adjoint V ⊗ₘ D.adjoint V) ≫ (V ⊗ₘ V)) =
        carrierL B.mul q ⊗ₘ carrierL B.mul q := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, B.carrierL_pullProj V h1]
    rw [e2]
    simp only [Category.assoc]
    have h4 := congrArg (fun t => (V ⊗ₘ V) ≫ t ≫ D.adjoint V) hcomm
    simp only [Category.assoc] at h4
    rw [h4, reassoc_of% e3]
  · rw [pull_unit, hunit, Category.assoc, Category.assoc, reassoc_of% (B.point_pullProj V h1 hq)]

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
