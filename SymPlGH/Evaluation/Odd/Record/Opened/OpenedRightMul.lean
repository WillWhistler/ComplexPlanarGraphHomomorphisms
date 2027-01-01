module

public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants

/-!
# Right multiplications of the reference as opened maps of the empty word (Lemma 13.25)

Lemma 13.25 (opened maps; a map of the empty word is a multiplication of the reference).

* `rmulO k`: the opened map of the empty word whose value at the unit is the right multiplication by `k`,
  `x ⊗ y ↦ x y k`; it is left linear and commutes with the left multiplications (`leftLinear_rmulO`,
  `leftComm_rmulO`), and composes as the product in the reverse order (`ocomp_rmulO`);
* `rmulO_eq_ocut`: for a central `k` it is the cut by `k`;
* `recordWordRealizeAtL_nil`: the realization along a chain of a left-linear map between the openings of the empty
  word is the right multiplication by the image under the column map of its value at the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The right multiplication by `k` as an opened map of the empty word**: `x ⊗ y ↦ x y k`. -/
def rmulO (k : R.Reg → L.K) : R.OMap [] [] :=
  leftExtend (R.regAlgebra laws)
    (R.rightMul k ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K))

variable {laws}

/-- The unit reading of the opened right multiplication by `k` is the right multiplication by `k` on
the empty word. -/
theorem atUnit_rmulO (k : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (rmulO laws k) =
      R.rightMul k ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) :=
  atUnit_leftExtend _ _

/-- The opened right multiplication is left linear. -/
theorem leftLinear_rmulO (k : R.Reg → L.K) : R.LeftLinear (rmulO laws k) :=
  R.leftLinear_leftExtend laws _

/-- The opened right multiplication commutes with the left action. -/
theorem leftComm_rmulO (k : R.Reg → L.K) : R.LeftComm laws (rmulO laws k) := by
  intro x
  rw [atUnit_rmulO, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact congrArg (· ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K))
    (R.rightMul_comm_leftMul laws k x).symm

/-- A left-linear map after a right multiplication. -/
theorem ocomp_leftExtend_rmulO {v : List (Fin R.letters)}
    (Z : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim []) L.K) (k : R.Reg → L.K) :
    ocomp laws (leftExtend (R.regAlgebra laws) Z) (rmulO laws k) =
      leftExtend (R.regAlgebra laws)
        (Z * (R.rightMul k ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K))) := by
  rw [ocomp, compNode_leftExtend, atUnit_rmulO]

/-- **Right multiplications compose as the product in the reverse order.** -/
theorem ocomp_rmulO (a b : R.Reg → L.K) : ocomp laws (rmulO laws a) (rmulO laws b) = rmulO laws (R.prod b a) := by
  rw [rmulO, ocomp_leftExtend_rmulO, ← Matrix.mul_kronecker_mul, Matrix.one_mul, R.rightMul_mul_rightMul laws]
  rfl

/-- Right multiplication is additive. -/
theorem rightMul_add' (a b : R.Reg → L.K) : R.rightMul (a + b) = R.rightMul a + R.rightMul b := by
  ext i j
  simp only [rightMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right multiplication commutes with scalar multiplication. -/
theorem rightMul_smul' (c : L.K) (a : R.Reg → L.K) : R.rightMul (c • a) = c • R.rightMul a := by
  ext i j
  simp only [rightMul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The opened right multiplication is additive. -/
theorem rmulO_add (a b : R.Reg → L.K) : rmulO laws (a + b) = rmulO laws a + rmulO laws b := by
  ext p q
  simp only [rmulO, leftExtend, Matrix.of_apply, Matrix.add_apply, rightMul_add', Matrix.add_kronecker, mul_add,
    Finset.sum_add_distrib]

/-- The opened right multiplication commutes with scalar multiplication. -/
theorem rmulO_smul (c : L.K) (a : R.Reg → L.K) : rmulO laws (c • a) = c • rmulO laws a := by
  ext p q
  simp only [rmulO, leftExtend, Matrix.of_apply, Matrix.smul_apply, rightMul_smul', Matrix.smul_kronecker,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The opened right multiplication by zero is zero. -/
theorem rmulO_zero : rmulO laws (0 : R.Reg → L.K) = 0 := by
  have h := rmulO_smul (laws := laws) 0 (0 : R.Reg → L.K)
  rwa [zero_smul, zero_smul] at h

/-- The opened right multiplication commutes with finite sums. -/
theorem rmulO_sum {ι : Type} (s : Finset ι) (a : ι → R.Reg → L.K) :
    rmulO laws (∑ j ∈ s, a j) = ∑ j ∈ s, rmulO laws (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, rmulO_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, rmulO_add, ih]

/-- **For a central element the right multiplication is the cut.** -/
theorem rmulO_eq_ocut {k : R.Reg → L.K} (hk : R.IsCentral k) : rmulO laws k = ocut R k (oid laws []) := by
  rw [R.eq_leftExtend_atUnit laws (obimod_ocut hk (obimod_oid laws [])).1, atUnit_ocut, oid_eq_leftExtend,
    atUnit_leftExtend, Matrix.mul_one, rmulO, hk]

/-! ### The realization of a map of the empty word -/

variable (laws) {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {Rs : F.SlotResolution sort k} {m' : Matrix (Fin R.rdim) (Fin R.rdim × Fin R.rdim) ℂ}
  {η' : Matrix (Fin R.rdim) Unit ℂ} (C : RefChain Rs m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b))
  (eu : WordIdx R.letterDim [] ≃ Y) (ev : WordIdx R.letterDim [] ≃ Z)
  (hK : MatOverL L C.K) (hu : MatOverL L Rs.unitCol)

/-- **The realization of a map between the openings of the empty word is the right multiplication by the image of
its value at the unit** under the column map of the chain. -/
theorem recordWordRealizeAtL_nil {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    (κ : R.Reg → L.K)
    (hκ : ∀ i, L.complexEmbedding (κ i) = (C.K * fcol Rs.unitCol f (ev ()) (eu ())) i ()) :
    recordWordRealizeAtL laws C hm eu ev hK hu hf = rmulO laws κ := by
  refine (recordWordRealizeAtL_eq laws C hm eu ev hK hu hf _ ?_)
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [recordWordRealizeMatAt_apply]
  cases a
  cases b
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, rightMul, Matrix.of_apply,
    map_sum, map_mul, hm, hκ, RefChain.realizeMat, indMat, Matrix.sum_apply, Matrix.single_apply]
  have hy : ∀ c : Y, c = eu () := fun c => by
    have e := eu.apply_symm_apply c
    rw [show eu.symm c = () from rfl] at e
    exact e.symm
  have hz : ∀ c : Z, c = ev () := fun c => by
    have e := ev.apply_symm_apply c
    rw [show ev.symm c = () from rfl] at e
    exact e.symm
  rw [Finset.sum_eq_single (eu ()) (fun c _ hc => absurd (hy c) hc) (by simp),
    Finset.sum_eq_single (ev ()) (fun c _ hc => absurd (hz c) hc) (by simp)]
  simp only [and_self, ite_true, mul_one, frobRight, Matrix.of_apply]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
