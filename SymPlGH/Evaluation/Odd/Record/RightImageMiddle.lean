module

public import SymPlGH.Evaluation.Odd.Record.RightCutOpKron
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLaws

/-!
# The right image of a cut unit from the calculation in the middle register (Lemma 15.17)

Lemma 15.17.

Before carrying through the first letter, the copied pin selects one pin of a pinned operator (`before_carry_pin`);
carrying a second-letter action through the first letter (`carry_second_action`) and the passed action read through
a unitary (`second_action_passed`) give the right image of a cut unit as a left multiplication
(`right_image_of_middle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
variable {r Y Z H T : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype H] [Fintype T] [DecidableEq T]

/-- Pinning before the carry: the pinned sum at `o` is the scaled pin times the sum of the readers
tensored with the `o`-th factors. -/
theorem before_carry_pin (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ)
    (N : H → T → Matrix Z Z ℂ) (o : T) (a : ℂ)
    (ho : ∀ t, F o * F t = if t = o then F o else 0) :
    (a • (F o ⊗ₖ (1 : Matrix Z Z ℂ))) * (∑ t, ∑ h, (F t * R h) ⊗ₖ N h t) =
      (a • (F o ⊗ₖ (1 : Matrix Z Z ℂ))) * (∑ h, R h ⊗ₖ N h o) := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Fintype.sum_eq_single o]
  · simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ho, ite_true]
  · intro t ht
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ho, ite_eq_right ht, Matrix.zero_mul, Matrix.zero_kronecker]

/-- Carrying a sum of readers tensored with factors through the passage gives the readers tensored
with the passed sums. -/
theorem carry_second_action (P : RefPassage r Y ℂ) (R : H → Matrix r r ℂ)
    (S : H → H → Matrix Y Y ℂ) (N : H → Matrix Z Z ℂ)
    (hm : ∀ h, rightCutMat P (R h) = ∑ l, R l ⊗ₖ (S h l)ᴴ) :
    rightCutOp P (∑ h, R h ⊗ₖ N h) = ∑ l, R l ⊗ₖ (∑ h, (S h l)ᴴ ⊗ₖ N h) := by
  rw [rightCutOp_finsetSum]
  simp only [fun h => rightCutOp_kron_of_cut P (R h) (N h) R (fun l => (S h l)ᴴ) (hm h)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The right image of the middle: the right cut of `K` on `V` is `G ⊗ 1` on `V`. -/
theorem right_image_of_middle (P : RefPassage r Y ℂ) (F : T → Matrix r r ℂ)
    (R : H → Matrix r r ℂ) (S : H → H → Matrix Y Y ℂ) (N : H → T → Matrix Z Z ℂ)
    (o : T) (a : ℂ) (B K : Matrix (r × Z) (r × Z) ℂ)
    (U : Matrix (Y × Z) (Y × Z) ℂ) (s : H → Matrix (Y × Z) (Y × Z) ℂ)
    (D Θ : Matrix (r × (Y × Z)) (r × (Y × Z)) ℂ) (G : Matrix r r ℂ)
    (ho : ∀ t, F o * F t = if t = o then F o else 0)
    (hB : B = a • (F o ⊗ₖ (1 : Matrix Z Z ℂ)))
    (hK : K = ∑ t, ∑ h, (F t * R h) ⊗ₖ N h t)
    (hm : ∀ h, rightCutMat P (R h) = ∑ l, R l ⊗ₖ (S h l)ᴴ)
    (hs : ∀ l, (∑ h, (S h l)ᴴ ⊗ₖ N h o) * U = U * (s l)ᴴ)
    (hD : D * Θ = Θ)
    (hg : (∑ h, R h ⊗ₖ (s h)ᴴ) * D = (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * D)
    (hcomm : rightCutOp P B * (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) =
      (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * rightCutOp P B)
    (V : Matrix (r × (Y × Z)) (r × (Y × Z)) ℂ)
    (hV : V = ((1 : Matrix r r ℂ) ⊗ₖ U) * Θ)
    (hB0 : rightCutOp P B * V = V)
    (hB1 : rightCutOp P B * (rightCutOp P K * V) = rightCutOp P K * V) :
    rightCutOp P K * V = (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * V := by
  have e : B * K = B * (∑ h, R h ⊗ₖ N h o) := by
    rw [hB, hK, before_carry_pin F R N o a ho]
  have g : (∑ h, R h ⊗ₖ (s h)ᴴ) * Θ = (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * Θ := by
    simpa only [Matrix.mul_assoc, hD] using congrArg (· * Θ) hg
  have f : rightCutOp P (∑ h, R h ⊗ₖ N h o) * V =
      (G ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * V := by
    rw [hV, carry_second_action P R S _ hm, ← Matrix.mul_assoc]
    have e' : (∑ l, R l ⊗ₖ (∑ h, (S h l)ᴴ ⊗ₖ N h o)) * ((1 : Matrix r r ℂ) ⊗ₖ U) =
        ((1 : Matrix r r ℂ) ⊗ₖ U) * (∑ l, R l ⊗ₖ (s l)ᴴ) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hs]
    rw [e', Matrix.mul_assoc, g, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [← hB1, ← Matrix.mul_assoc, rightCutOp_mul, e, ← rightCutOp_mul, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hB0]
end SymPlGH.Evaluation.Odd.Record.RecordDatum
