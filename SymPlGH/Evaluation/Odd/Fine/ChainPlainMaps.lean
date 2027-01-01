module

public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Fine.ChainCoupon

/-!
# The realization of a map acting only on the words

Lemma 15.17 (the base change: the representatives open by the old algebra), Lemma 15.16.

A map `1 ⊗ M` of the openings acting only on the word coordinates commutes with the left multiplications of the
reference (`leftLin_one_kron`), and its induced map along a chain is `1 ⊗ M` (`indMat_one_kron`,
`RefChain.realizeMat_one_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker


section Induce

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) (laws' : SpecialDaggerFrobeniusMatrix m' η' 1)
  (K : Matrix X' X ℂ)
  (hmul : ∀ a b : Matrix X Unit ℂ, K * (frobeniusLeftAction m a * b) = frobeniusLeftAction m' (K * a) * (K * b))
  (hunit : K * η = η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include laws laws' hmul hunit in
/-- **The induced map of a map acting only on the word coordinates is the same map.** -/
theorem indMat_one_kron (M : Matrix Z Y ℂ) : indMat m' η K ((1 : Matrix X X ℂ) ⊗ₖ M) = (1 : Matrix X' X' ℂ) ⊗ₖ M := by
  have h := eq_zero_of_leftLin_wire laws' K hunit
    (leftLin_sub (leftLin_indMat laws' K (η := η) ((1 : Matrix X X ℂ) ⊗ₖ M)) (leftLin_one_kron m' M))
    (by rw [Matrix.sub_mul, indMat_wire laws K hmul (leftLin_one_kron m M), ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, sub_self])
  exact sub_eq_zero.mp h

end Induce

section Chain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (C : RefChain R m' η') {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The realization along a chain of a map acting only on the word coordinates is the same map.** -/
theorem RefChain.realizeMat_one_kron (M : Matrix Z Y ℂ) :
    C.realizeMat ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) = (1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ M :=
  indMat_one_kron R.specialDaggerFrobenius C.laws C.K C.mul C.unit M

end Chain

end SymPlGH.Evaluation.Odd.Fine
