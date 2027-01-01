module

public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# The opened reader at one copy (Lemmas 13.19 and 15.16)

Lemma 13.19 and Lemma 15.16 (`F(P_0) =
∑_r L(z^R_r) R(z^R_r)`).

For pointed slots whose images are central, a single term of Lemma 13.19:
`(L(z_i) ⊗ 1) R(z_i) = L(z_i) ⊗ ρ'_p` (`PointedSlots.leftMul_rightAct`), where `ρ'_p` is the reader of
the point through the inverse passage of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Finset
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

namespace PointedSlots

variable {m : Matrix G (G × G) 𝕜} {e : G → 𝕜} (S : PointedSlots m e)

/-- **(Lemma 13.19) at one copy**: `(L(z_i) ⊗ 1) R(z_i) = L(z_i) ⊗ ρ'_p`. -/
theorem leftMul_rightAct {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (central : S.Central)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (i : Fin S.slots) :
    (leftMulM m (S.z i) ⊗ₖ (1 : Matrix Y Y 𝕜)) * rightActM m c' (S.z i) =
      leftMulM m (S.z i) ⊗ₖ S.readerInv cD' S.point := by
  have hc : leftMulM m (S.z i) = rightMulM m (S.z i) := leftMulM_eq_rightMulM m (S.z i) (central i)
  have term : ∀ x, leftMulM m (S.z i) * rightMulM m (fun k => S.γ i k x) =
      if x = S.point then leftMulM m (S.z i) else 0 := by
    intro x
    rw [hc, rightMulM_mul m hm]
    have prod : (fun t => ∑ a, ∑ b, m t (a, b) * S.γ i a x * S.z i b) =
        if x = S.point then S.z i else 0 := by
      funext t
      rw [show (∑ a, ∑ b, m t (a, b) * S.γ i a x * S.z i b) = if x = S.point then S.γ i t x else 0 from
        S.mul i x S.point t]
      by_cases h : x = S.point
      · subst h; simp [z]
      · simp [h]
    rw [prod]
    by_cases h : x = S.point
    · simp [h]
    · simp only [h, ite_false]
      ext k' k
      simp [rightMulM]
  rw [S.rightAct_point inv invD passes i, Finset.mul_sum, Finset.sum_eq_single S.point]
  · rw [← mul_kronecker_mul, term]
    simp
  · intro x _ hx
    rw [← mul_kronecker_mul, term]
    simp [hx]
  · simp

end PointedSlots

end SymPlGH.Evaluation.Odd.Structure
