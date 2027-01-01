module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeGradeOps

/-!
# Products of families read block by block on the fibre over the pairs

See Lemmas 17.16 and 17.27.

Families on the regular fibre with the move of a fermion read block by block in the exponent of the right label
multiply, add and vanish block by block. So identities among products of such families at all labels hold at all
pairs: equal products through different middle words (`liftPair_mul_eq_mul`), vanishing products of two, three or
four families (`liftPair_mul_zero`, `liftPair_mul₃_zero`, `liftPair_mul₄_zero`), absorption by two sums of families
(`liftPair_eq_sum_mul_sum_mul`), factorizations through two sums (`liftPair_eq_mul_sum_mul_sum`), and the sums of the
tags of a grade (`tagGradeSum_liftPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.RegularFermionFibre

open SymPlGH.Decision.Spaces Word Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **A product of two families vanishing at all labels vanishes at all pairs.** -/
theorem liftPair_mul_zero {X Y Z : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ} (h : ∀ a c, H a c * K a c = 0) (a c : J₀) :
    R.liftPair H a c * R.liftPair K a c = 0 := by
  rw [← R.liftPair_mul]
  simp only [liftPair, h]
  exact blockDiagonal'_zero

/-- **A product of four families vanishing at all labels vanishes at all pairs.** -/
theorem liftPair_mul₄_zero {X Y Z V U : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx U a c) (R.Idx V a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx V a c) (R.Idx Z a c) ℂ}
    {G : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {E : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ}
    (h : ∀ a c, H a c * K a c * G a c * E a c = 0) (a c : J₀) :
    R.liftPair H a c * R.liftPair K a c * R.liftPair G a c * R.liftPair E a c = 0 := by
  rw [← R.liftPair_mul, ← R.liftPair_mul, ← R.liftPair_mul]
  simp only [liftPair, h]
  exact blockDiagonal'_zero

/-- **An identity of two products of families through different middle words at all labels holds at all pairs.** -/
theorem liftPair_mul_eq_mul {X Y Y' Z : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ}
    {H' : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y' a c) ℂ}
    {K' : ∀ a c : J₀ × Bool, Matrix (R.Idx Y' a c) (R.Idx X a c) ℂ} (h : ∀ a c, H a c * K a c = H' a c * K' a c)
    (a c : J₀) : R.liftPair H a c * R.liftPair K a c = R.liftPair H' a c * R.liftPair K' a c := by
  rw [← R.liftPair_mul, ← R.liftPair_mul]
  simp only [liftPair, h]

variable {W : Word L}

/-- **Absorption by two sums of families at all labels holds at all pairs.** -/
theorem liftPair_eq_sum_mul_sum_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (B : κ → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (K : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (h : ∀ a c, K a c = (∑ p, A p a c) * (∑ q, B q a c) * K a c) (a c : J₀) :
    R.liftPair K a c = (∑ p, R.liftPair (A p) a c) * (∑ q, R.liftPair (B q) a c) * R.liftPair K a c := by
  rw [← R.liftPair_sum, ← R.liftPair_sum, ← R.liftPair_mul, ← R.liftPair_mul]
  exact R.liftPair_congr _ _ h a c

/-- **A factorization through two sums of families at all labels holds at all pairs.** -/
theorem liftPair_eq_mul_sum_mul_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (G : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (A : ι → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (B : κ → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (K : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (h : ∀ a c, K a c = G a c * (∑ p, A p a c) * (∑ q, B q a c)) (a c : J₀) :
    R.liftPair K a c = R.liftPair G a c * (∑ p, R.liftPair (A p) a c) * (∑ q, R.liftPair (B q) a c) := by
  rw [← R.liftPair_sum, ← R.liftPair_sum, ← R.liftPair_mul, ← R.liftPair_mul]
  exact R.liftPair_congr _ _ h a c

open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon in
/-- **The sum of the tags of a grade read block by block is the block-by-block sum.** -/
theorem tagGradeSum_liftPair {Gy : L → Type} [∀ y, Fintype (Gy y)] {G : Type} [DecidableEq G]
    (Tf : ∀ y, Gy y → ∀ a b : J₀ × Bool, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
    (grOf : ∀ y, Gy y → G) (y : L) (h : G) (a c : J₀) :
    tagGradeSum (R := R.pairFibre) (fun y g => R.liftPair (Tf y g)) grOf y h a c =
      R.liftPair (tagGradeSum (R := R.toRegularFibre) Tf grOf y h) a c := by
  unfold tagGradeSum
  exact (R.liftPair_sum _ _ a c).symm

end SymPlGH.Evaluation.Ordinary.RegularFermionFibre
