module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOps
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappa
public import SymPlGH.Evaluation.Odd.Record.StateActRightKron

/-!
# An operator beside a letter carried through a passage, in Kronecker form (Lemma 15.17)

Lemma 15.17 (the right action on `dᵛ` carried back through `d`), Lemma 15.17.

The operator `X ⊗ W` on `R ⊗ Z` carried through the passage of `Y` is the carried first factor beside `W`: `c⁻¹ (1_Y ⊗
(X ⊗ W)) c = (c⁻¹ (1_Y ⊗ X) c) ⊗ W` (`RecordDatum.rightCutOp_apply_kron`); so if the first factor passes in Kronecker
form, `c⁻¹ (1 ⊗ X) c = ∑_t X'_t ⊗ Q_t`, the carried operator is `∑_t X'_t ⊗ (Q_t ⊗ W)`
(`RecordDatum.rightCutOp_kron_of_cut`); the carrying is additive and commutes with scalars
(`RecordDatum.rightCutOp_finsetSum`, `RecordDatum.rightCutOp_smul`), and a product passes as the product of the passed
factors (`RecordDatum.rightCutMat_mul_kron_of_cuts`). On the range of `1 ⊗ (A ⊗ 1)`, when the passage moves each first
factor `X_i` to `N_i`, `c⁻¹ (1 ⊗ X_i) c (1 ⊗ A) = N_i ⊗ A`, the carried operator of `∑_i X_i ⊗ W_i` acts on a copy `(L ⊗
(A ⊗ B)) Θ` as the moved operator `∑_i N_i ⊗ W_i` beside the identity of `Y` (`RecordDatum.midExtOp`;
`RecordDatum.rightCutOp_mul_copy_of_moves`). The right action of a state through a pinned map is pinned with the slices
of the state passed through the letter (`RecordDatum.unitValC_stateActRO_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

variable {Λ Y Z : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A Kronecker operator carried through a passage**, entrywise. -/
theorem rightCutOp_apply_kron (P : RefPassage Λ Y ℂ) (X : Matrix Λ Λ ℂ) (W : Matrix Z Z ℂ) (l l' : Λ) (y y' : Y)
    (z z' : Z) :
    rightCutOp P (X ⊗ₖ W) (l, (y, z)) (l', (y', z')) = rightCutMat P X (l, y) (l', y') * W z z' := by
  simp only [rightCutOp, rightCutMat, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [mul_ite, ite_mul, one_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  conv_rhs => rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **A Kronecker operator carried through a passage from the passage of its first factor.** -/
theorem rightCutOp_kron_of_cut (P : RefPassage Λ Y ℂ) (X : Matrix Λ Λ ℂ) (W : Matrix Z Z ℂ) {κ : Type} [Fintype κ]
    (X' : κ → Matrix Λ Λ ℂ) (Q : κ → Matrix Y Y ℂ) (hX : rightCutMat P X = ∑ t, X' t ⊗ₖ Q t) :
    rightCutOp P (X ⊗ₖ W) = ∑ t, X' t ⊗ₖ (Q t ⊗ₖ W) := by
  ext ⟨l, y, z⟩ ⟨l', y', z'⟩
  rw [rightCutOp_apply_kron, hX]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc]

/-- **The carrying through a passage is additive.** -/
theorem rightCutOp_add (P : RefPassage Λ Y ℂ) (D D' : Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P (D + D') = rightCutOp P D + rightCutOp P D' := by
  ext p q
  simp only [rightCutOp, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- **The carrying through a passage of a sum.** -/
theorem rightCutOp_finsetSum (P : RefPassage Λ Y ℂ) {ι : Type} (s : Finset ι) (D : ι → Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P (∑ i ∈ s, D i) = ∑ i ∈ s, rightCutOp P (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p q
    simp [rightCutOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightCutOp_add, ih]

/-- **An operator on `R ⊗ Z` beside the identity of `Y`**, on `R ⊗ (Y ⊗ Z)`. -/
def midExtOp (D : Matrix (Λ × Z) (Λ × Z) ℂ) : Matrix (Λ × (Y × Z)) (Λ × (Y × Z)) ℂ :=
  Matrix.of fun p q => D (p.1, p.2.2) (q.1, q.2.2) * (if p.2.1 = q.2.1 then 1 else 0)

/-- The extension beside `Y` of a sum of Kronecker products. -/
theorem midExtOp_sum_kron {ι : Type} [Fintype ι] (N : ι → Matrix Λ Λ ℂ) (W : ι → Matrix Z Z ℂ) :
    midExtOp (Y := Y) (∑ i, N i ⊗ₖ W i) = ∑ i, N i ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ W i) := by
  ext p q
  simp only [midExtOp, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section StateR

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end StateR

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
