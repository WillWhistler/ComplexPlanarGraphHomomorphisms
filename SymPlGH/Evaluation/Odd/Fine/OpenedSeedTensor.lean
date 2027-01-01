module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Fine.BimModuleFlat

/-!
# The opening of the vectors of a carrier and the tensor comparison (Lemma 15.16, Lemma 13.19)

Lemma 15.16 (the fine host `C := D_R ⊗ D_L` with its chart and its product), Lemma 13.19.

At a component `p = V Vᴴ` passing a carrier `Y`, a vector `y` of the carrier opens to `(Vᴴ η) ⊗ y`, the vector `y`
placed at the image of the reference unit (`seedMat`). The comparison of the openings `F(Y) ⊗_K F(Z) → F(Y ⊗ Z)`
(`OpenedCarrierData.tensorMap`) sends the tensor of two opened vectors to the opening of their tensor
(`tensorMap_seed`): the multiplication map of the record reads the right action of `p η`, which is `p ⊗ 1` because `p`
passes the carrier, and `p (p η) = p η`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **The opening of the vectors of the carrier**: `y ↦ (Vᴴ η) ⊗ y`. -/
def seedMat : Matrix (Fin r × D.Y) D.Y ℂ := vecLeft (Vᴴ * η)

/-- The transported right action is linear in the point. -/
theorem passRightAct_eq_sum (b : X → ℂ) :
    Record.passRightAct (refRegAlgebra laws) D.recPass b =
      ∑ x, b x • Record.passRightAct (refRegAlgebra laws) D.recPass (Pi.single x 1) := by
  have hr : Record.rightMulR (refRegAlgebra laws) b =
      ∑ x, b x • Record.rightMulR (refRegAlgebra laws) (Pi.single x 1) := by
    ext i a
    simp only [Record.rightMulR, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [mul_comm]
  have hk : (1 : Matrix D.Y D.Y ℂ) ⊗ₖ (∑ x, b x • Record.rightMulR (refRegAlgebra laws) (Pi.single x 1)) =
      ∑ x, b x • ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) (Pi.single x 1)) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Record.passRightAct, hr, hk, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The multiplication map of the record on two opened vectors**: `j (a ⊗ y ⊗ b ⊗ y') = r(b) (a ⊗ y) ⊗ y'`. -/
theorem jMat_vecLeft_kron (a b : Matrix X Unit ℂ) :
    jMat D₁ D₂ * ((vecLeft a : Matrix (X × D₁.Y) D₁.Y ℂ) ⊗ₖ (vecLeft b : Matrix (X × D₂.Y) D₂.Y ℂ)) =
      Matrix.of fun (p : X × (D₁.Y × D₂.Y)) (q : D₁.Y × D₂.Y) =>
        (Record.passRightAct (refRegAlgebra laws) D₁.recPass (fun g => b g ()) *
          (vecLeft a : Matrix (X × D₁.Y) D₁.Y ℂ)) (p.1, p.2.1) q.1 * if p.2.2 = q.2 then 1 else 0 := by
  ext ⟨x', y, y'⟩ ⟨u, u'⟩
  rw [passRightAct_eq_sum D₁ (fun g => b g ())]
  simp only [jMat, Record.jt, Matrix.mul_apply, of_apply, kroneckerMap_apply, vecLeft_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : y' = u'
  · subst h
    simp only [ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [h]

variable (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ) (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
  (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
  (pass : PassesCarrier m η c₃ (V * Vᴴ))

/-- **The comparison of the openings sends opened vectors to the opened tensor** (Lemma 13.19):
`g ((Vᴴ η ⊗ y) ⊗ (Vᴴ η ⊗ y')) = Vᴴ η ⊗ (y ⊗ y')`. -/
theorem tensorMap_seed :
    tensorMap D₁ D₂ * (D₁.seedMat ⊗ₖ D₂.seedMat) =
      (vecLeft (Vᴴ * η) : Matrix (Fin r × (D₁.Y × D₂.Y)) (D₁.Y × D₂.Y) ℂ) := by
  have h_vv : Vᴴ * V = 1 := hV.iso
  have hW (D : OpenedCarrierData laws std hV hp) : D.W * D.seedMat = vecLeft (V * Vᴴ * η) := by
    rw [W, seedMat, kron_one_mul_vecLeft, Matrix.mul_assoc]
  have hpass : Record.passRightAct (refRegAlgebra laws) D₁.recPass (fun g => (V * Vᴴ * η) g ()) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ) := D₁.pass
  have hpp : V * Vᴴ * (V * Vᴴ * η) = V * Vᴴ * η := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, h_vv, Matrix.one_mul]
  have hK : (Matrix.of fun (p : X × (D₁.Y × D₂.Y)) (q : D₁.Y × D₂.Y) =>
      (vecLeft (V * Vᴴ * η) : Matrix (X × D₁.Y) D₁.Y ℂ) (p.1, p.2.1) q.1 * if p.2.2 = q.2 then 1 else 0) =
      (vecLeft (V * Vᴴ * η) : Matrix (X × (D₁.Y × D₂.Y)) (D₁.Y × D₂.Y) ℂ) := by
    ext ⟨x, y, y'⟩ ⟨u, u'⟩
    simp only [of_apply, vecLeft_apply]
    by_cases h1 : y = u <;> by_cases h2 : y' = u' <;> simp [h1, h2]
  rw [tensorMap, Matrix.mul_assoc, ← mul_kronecker_mul, hW, hW, Matrix.mul_assoc, jMat_vecLeft_kron, hpass,
    kron_one_mul_vecLeft, hpp, hK, kron_one_mul_vecLeft]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, h_vv, Matrix.one_mul]

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
