module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# A central element passed literally by a carrier passes the carrier (Section 15)

Lemma 15.17, Lemma 13.19
(the right action `r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})` of the opening).

For a carrier passed by the reference through a unitary `c` natural for the product, and a
central element `z` of the reference whose point `z η` is passed literally
(`c (z η ⊗ y) = y ⊗ z η`):

* `passage_leftMul_of_literal`: `c` is natural for left multiplication by `z`,
  `(1 ⊗ z) c = c (z ⊗ 1)` (pass the second factor, then `z` literally);
* `passesCarrier_of_literal`: the right action of `z` on the opening is its left action,
  `PassesCarrier m η c z`: `z` commutes with the opened carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}

include laws in
/-- **A passage natural for the product moves left multiplication by a literally passed
element.** -/
theorem passage_leftMul_of_literal
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {z : Matrix X X ℂ} (hz : z ∈ regularAlg m laws)
    (lit : ∀ y' t y₁, ∑ x, c (y', t) (x, y₁) * (z * η) x () = if y' = y₁ then (z * η) t () else 0) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ z) * c = c * (z ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hL : z = frobeniusLeftAction m (z * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one z) hz
  have hzapp : ∀ i j, z i j = ∑ x, m i (x, j) * (z * η) x () := by
    intro i j
    conv_lhs => rw [hL]
    simp [frobeniusLeftAction_apply]
  ext ⟨y', v⟩ ⟨k, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.mem_univ, ite_true, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq']
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  symm
  calc ∑ t, c (y', v) (t, y) * z t k
      = ∑ x, (z * η) x () * ∑ t, c (y', v) (t, y) * m t (x, k) := by
        simp only [hzapp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ x, ∑ y₁, ∑ s, ∑ t, (z * η) x () * (c (y₁, s) (k, y) * c (y', t) (x, y₁) * m v (t, s)) := by
        simp only [passMul, Finset.mul_sum]
    _ = ∑ y₁, ∑ s, ∑ t, ∑ x, (z * η) x () * (c (y₁, s) (k, y) * c (y', t) (x, y₁) * m v (t, s)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ y₁, ∑ s, ∑ t, c (y₁, s) (k, y) * m v (t, s) *
          (∑ x, c (y', t) (x, y₁) * (z * η) x ()) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ s, ∑ t, c (y', s) (k, y) * m v (t, s) * (z * η) t () := by
        simp only [lit, mul_ite, mul_zero]
        rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp only [ite_true]
    _ = ∑ s, z v s * c (y', s) (k, y) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hzapp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring

include laws in
/-- **A central element passed literally by a carrier acts equally on both sides of its
opening** (Lemma 15.17). -/
theorem passesCarrier_of_literal (cu : cᴴ * c = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {z : Matrix X X ℂ} (hz : z ∈ regularAlg m laws)
    (central : ∀ T ∈ regularAlg m laws, z * T = T * z)
    (lit : ∀ y' t y₁, ∑ x, c (y', t) (x, y₁) * (z * η) x () = if y' = y₁ then (z * η) t () else 0) :
    PassesCarrier m η c z := by
  have hR : frobRight m (z * η) = z := by
    refine (eq_frobRight_of_comm laws z fun a => ?_).symm
    exact central _ (frobeniusLeftAction_intertwines m a laws.assoc)
  unfold PassesCarrier openedRight
  rw [hR, Matrix.mul_assoc, passage_leftMul_of_literal laws passMul hz lit, ← Matrix.mul_assoc, cu,
    Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Fine
