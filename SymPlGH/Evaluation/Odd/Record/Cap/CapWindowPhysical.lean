module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTreeRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelReduced
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestKeep

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window operator of a cap layer from the prefix of caps and the tree state

Lemma 15.23 (`M_z` closes `T_1` and `T_2` of `t_j(z) t_j(z)^*` by the positive partial
trace).

Before the `j`-th cap of a cap system `c` after a tree state `m`, the value of the prefix of depth `j + 1` of the record
expression is the value of the prefix of depth `j` of `c` after the value of `m`, at the top labels `1`
(`termX_spinePrefix_comp_succ`). The bent prefix at a cut `z` by a self-adjoint central idempotent, times its adjoint,
is the bend `Ccap · sandwich_{l^v r^v}(A L_z A^*) · Ccap^*` (`kernYAt_mul_adj`), as at the root (`kernY_mul_adj`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The cut on the unit word -/

include laws in
/-- `L_z` on the unit word is self-adjoint for a self-adjoint `z`. -/
theorem adj_cutMat {z : R.Reg → L.K} (hzs : R.star z = z) : R.adj (R.cutMat z) = R.cutMat z := by
  have h := adj_leftMul' laws z
  rw [hzs] at h
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply] at this ⊢
  exact this

include laws in
/-- `L_z` on the unit word is idempotent for an idempotent `z`. -/
theorem cutMat_mul_cutMat {z : R.Reg → L.K} (hzz : R.prod z z = z) : R.cutMat z * R.cutMat z = R.cutMat z := by
  have h : R.leftMul z * R.leftMul z = R.leftMul z := by rw [leftMul_mul_leftMul laws, hzz]
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, cutMat, Matrix.of_apply] at this ⊢
  exact this

/-- **The window operator of a cap layer at a cut** (for Lemma 15.23): for a self-adjoint idempotent `z`,
`Y Y^* = Ccap · sandwich_{l^v r^v}(A L_z A^*) · Ccap^*`, `Y` the bent prefix at the cut `z`. -/
theorem kernYAt_mul_adj {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernYAt laws z l u r A * R.adj (R.kernYAt laws z l u r A) =
      R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat z * R.adj A) *
        R.adj (R.capsAround l u r) := by
  unfold kernYAt
  rw [R.adj_mul, adj_sandwich, Matrix.mul_assoc, ← Matrix.mul_assoc (R.sandwich laws _ _ _), sandwich_mul,
    R.adj_mul, adj_cutMat laws hzs, ← Matrix.mul_assoc]
  congr 2
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc (R.cutMat z), cutMat_mul_cutMat laws hzz, ← Matrix.mul_assoc]

/-! ### The prefix of a record expression after its tree state -/

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
