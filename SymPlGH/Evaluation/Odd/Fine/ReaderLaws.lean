module

public import SymPlGH.Evaluation.Odd.Fine.SecondFactor
public import SymPlGH.Evaluation.Odd.Fine.LetterEnds

/-!
# Matrix laws of the opened readers of an action (Section 15)

Lemma 15.16 (the opened readers `Π_k` are orthogonal projections on
`F(D)`; `μ(P_a ⊗ P_0)μ^* = P_a / s`; `η` lies in `Π_0 F(D)`), for any reference product
`m`, passage `c'` and reader `ρ`.

The reader of an action `∑ₓ R(h_x) ⊗ ρ_x` commutes with the left actions `T ⊗ 1` of the reference,
since left and right multiplications commute (`actionReader_left_comm`), and with its right actions,
since these are the right action through the passage followed by the point `Tη`
(`rightActM_eq_through`) and the reader passes the right action through the passage
(`actionReader_right_comm`). An operator `1 ⊗ Q` on the second factor passes the balance when the
unit passes the passage, so `N (Θ_a ⊗ (1 ⊗ Q)) N^* = ∑ₓ R(h_(a,x)) ⊗ μ (ρ_x ⊗ Q) μ^*`
(`openedMul_reader_unitReader`). An operator commuting with the left actions and fixing a central
vector fixes its unit columns (`FineCodeData.mul_unitColumns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

section Generic

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X]
  {m : Matrix G (G × G) ℂ} {η : Matrix G Unit ℂ}

/-- Right multiplication by `w` is the right Frobenius action of the column of `w`. -/
theorem rightMulM_eq_frobRight (w : G → ℂ) : rightMulM m w = frobRight m (colOf w) := rfl

/-- **The reader of an action commutes with the left actions of the reference.** -/
theorem actionReader_left_comm (laws : SpecialDaggerFrobeniusMatrix m η 1) (h : X → G → ℂ)
    (ρ : X → Matrix Y Y ℂ) {T : Matrix G G ℂ} (hT : T ∈ regularAlg m laws) :
    actionReader m h ρ * (T ⊗ₖ (1 : Matrix Y Y ℂ)) = (T ⊗ₖ (1 : Matrix Y Y ℂ)) * actionReader m h ρ := by
  have hT' : T = frobeniusLeftAction m (T * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT
  simp only [actionReader, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    rightMulM_eq_frobRight, hT', leftAction_mul_frobRight laws]

/-- The point `w` placed after the right action through the passage. -/
def pointAfter (w : G → ℂ) : Matrix ((G × Y) × G) (G × Y) ℂ :=
  Matrix.of fun q q' => if q.1 = q' then w q.2 else 0

/-- The right action of `w` through `c'` factors as the action through `c'` composed with the point
    after `w`. -/
theorem rightActM_eq_through (c' : Matrix (G × Y) (Y × G) ℂ) (w : G → ℂ) :
    rightActM m c' w = rightActThrough m c' * pointAfter (Y := Y) w := by
  ext ⟨i, y'⟩ ⟨a, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_eq_single a (fun a₂ h => Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero
      fun b _ => by simp [pointAfter, h]),
    Fintype.sum_eq_single y (fun y₂ h => Finset.sum_eq_zero fun b _ => by simp [pointAfter, h])]
  simp only [rightActM, rightActThrough, pointAfter, Matrix.of_apply, ite_true,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Θ` tensored with the identity commutes with the point after `w`. -/
theorem kron_one_pointAfter (Θ : Matrix (G × Y) (G × Y) ℂ) (w : G → ℂ) :
    (Θ ⊗ₖ (1 : Matrix G G ℂ)) * pointAfter (Y := Y) w = pointAfter (Y := Y) w * Θ := by
  ext ⟨q, b⟩ q'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single q' (fun p h => Finset.sum_eq_zero fun b₂ _ => by simp [pointAfter, h]),
    Fintype.sum_eq_single b (fun b₂ h => by simp [Ne.symm h]),
    Fintype.sum_eq_single q (fun p h => by simp [pointAfter, Ne.symm h])]
  simp [pointAfter, mul_comm]

/-- **A map passing the right action through the passage commutes with the right actions.** -/
theorem actionReader_right_comm (c' : Matrix (G × Y) (Y × G) ℂ) (Θ : Matrix (G × Y) (G × Y) ℂ)
    (hR : Θ * rightActThrough m c' = rightActThrough m c' * (Θ ⊗ₖ (1 : Matrix G G ℂ))) (w : G → ℂ) :
    Θ * rightActM m c' w = rightActM m c' w * Θ := by
  rw [rightActM_eq_through, ← Matrix.mul_assoc, hR, Matrix.mul_assoc, kron_one_pointAfter,
    ← Matrix.mul_assoc]


/-- The letter product conjugates a reader of an action tensored with `Q` on the last strand. -/
theorem openedLetterProduct_reader_kron (μ : Matrix Y (Y × Y) ℂ) (m : Matrix G (G × G) ℂ)
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) (Q : Matrix Y Y ℂ) :
    openedLetterProduct (G := G) μ * (actionReader m h ρ ⊗ₖ Q) * (openedLetterProduct (G := G) μ)ᴴ =
      ∑ x, rightMulM m (h x) ⊗ₖ (μ * (ρ x ⊗ₖ Q) * μᴴ) := by
  have split : actionReader m h ρ ⊗ₖ Q = ∑ x, (rightMulM m (h x) ⊗ₖ ρ x) ⊗ₖ Q := by
    ext p q
    simp [actionReader, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [openedLetterProduct_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, split,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_conj_assoc, perm_conj_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **The opened product with a reader of an action on the first factor and `1 ⊗ Q` on the
second**: the reader passes the balance by its right law, `1 ⊗ Q` passes it because the unit `e`
passes the passage (`R(e) = 1`, `R_act(e) = 1`), and the balance is a coisometry. -/
theorem openedMul_reader_unitReader (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (special : m * mᴴ = 1) (unitary : c' * c'ᴴ = 1)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (e : G → ℂ) (he : rightMulM m e = 1) (hae : rightActM m c' e = 1)
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ)
    (hR : actionReader m h ρ * rightActThrough m c' =
      rightActThrough m c' * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ))) (Q : Matrix Y Y ℂ) :
    openedMul m c' μ * (actionReader m h ρ ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ Q)) * (openedMul m c' μ)ᴴ =
      ∑ x, rightMulM m (h x) ⊗ₖ (μ * (ρ x ⊗ₖ Q) * μᴴ) := by
  have fac : actionReader m h ρ ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ Q) =
      (actionReader m h ρ ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) *
        ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ (rightMulM m e ⊗ₖ Q)) := by
    rw [he, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have second := openedBalance_mul_kron_right m c' hm hcm e Q
  rw [hae] at second
  have pass : openedBalance m c' * (actionReader m h ρ ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ Q)) =
      (actionReader m h ρ ⊗ₖ Q) * openedBalance m c' := by
    rw [fac, ← Matrix.mul_assoc, openedBalance_mul_kron m c' _ hR, Matrix.mul_assoc, second,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [openedMul_eq_balance, conjTranspose_mul, Matrix.mul_assoc (openedLetterProduct μ), pass,
    mul_coiso_assoc _ _ _ _ (openedBalance_coisometry m c' special unitary),
    openedLetterProduct_reader_kron]

end Generic

namespace FineCodeData

/-- A matrix commuting with the left action and fixing `ε` fixes the unit columns. -/
theorem mul_unitColumns {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K)
    (M : SymPlGH.Evaluation.Odd.Chains.RefBimodule K) (ε : Matrix M.ι Unit ℂ) (Z : Matrix M.ι M.ι ℂ)
    (hc : ∀ x, Z * M.left x = M.left x * Z) (hε : Z * ε = ε) :
    Z * unitColumns F M ε = unitColumns F M ε := by
  ext q j
  have e := congrFun (congrFun (show Z * (M.left (F.b j) * ε) = M.left (F.b j) * ε by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hε]) q) ()
  simpa [unitColumns, Matrix.mul_apply] using e

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
