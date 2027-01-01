module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

/-!
# The powers rule for a map cut by a central idempotent

Lemma 15.17 (the powers rule for the Gram of a chart; the scalar field: its primitive
idempotents are self-adjoint and central, linear combinations of actual elements, finer than the available supports).

For a central self-adjoint idempotent `c` and an opened bimodule map `P`, the Gram of the cut `c P` is the cut of the
Gram of `P`, `(c P)^† (c P) = c (P^† P)` (`RecordDatum.ocomp_oadj_ocut`); at the unit it is the product of the
idempotent `c ⊗ 1` with the Gram of `P`, and the two commute. So two proportional powers of the Gram of `P` give two
proportional powers of the Gram of `c P` (`RecordDatum.hpow_ocut`): the powers rule passes from a map to its cut by
an element of the scalar field, which need not be one physical diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The Gram of a cut by a central self-adjoint idempotent is the cut of the Gram**: `(c P)^† (c P) = c (P^† P)`. -/
theorem ocomp_oadj_ocut {c : R.Reg → L.K} (hc : R.IsCentral c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    {u v : List (Fin R.letters)} {P : R.OMap u v} (hP : R.OBimod laws P) :
    ocomp laws (oadj laws (ocut R c P)) (ocut R c P) = ocut R c (ocomp laws (oadj laws P) P) := by
  have hA := obimod_oadj laws hP
  rw [oadj_ocut laws hc P hP.2.1, hcs, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ hA.1 hA.2.1, ocut_ocut laws, hcc]

/-- **The powers rule passes to a cut** (Section 15): when two powers of the Gram of an opened bimodule map `P`, read
at the unit, are proportional, so are two powers of the Gram of its cut `c P` by a central self-adjoint idempotent. -/
theorem hpow_ocut {c : R.Reg → L.K} (hc : R.IsCentral c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    {u v : List (Fin R.letters)} {P : R.OMap u v} (hP : R.OBimod laws P)
    (h : ∃ n m, n < m ∧ ∃ k : L.K, k ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ m =
        k • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ n) :
    ∃ n m, n < m ∧ ∃ k : L.K, k ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocut R c P)) (ocut R c P)) ^ m =
        k • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocut R c P)) (ocut R c P)) ^ n := by
  obtain ⟨n, m, hnm, k, hk, hG⟩ := h
  have hB := obimod_ocomp (obimod_oadj laws hP) hP
  have hcut : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocut R c P)) (ocut R c P)) =
      (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) := by
    rw [ocomp_oadj_ocut laws hc hcs hcc hP, atUnit_ocut]
  have hcomm : Commute (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))
      (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)) := hB.2.1 c
  have hidem : IsIdempotentElem
      (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
    change (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
        R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)
    rw [← Matrix.mul_kronecker_mul, leftMul_mul_leftMul laws, hcc, Matrix.one_mul]
  refine ⟨n + 1, m + 1, Nat.succ_lt_succ hnm, k, hk, ?_⟩
  rw [hcut, hcomm.mul_pow, hcomm.mul_pow, hidem.pow_succ_eq, hidem.pow_succ_eq, pow_succ, hG, pow_succ,
    smul_mul_assoc, mul_smul_comm]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
