module

public import SymPlGH.Evaluation.Odd.Codes.FrobStandardTrace
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramIdemPoint
public import SymPlGH.Evaluation.Odd.Codes.FrobCompressPoint
/-!
# The counit of the points of a code (Lemma 15.17)

Lemma 15.17 (the standard form of a special code: the squared norm of the unit is the
dimension), Lemma 15.17.

For a code on its whole space with a symmetric counit the trace of the left multiplication is the counit
(`FrobCode.trace_lmul_of_counit_symm`). The matrix units of the code are independent (`FrobCode.muCols_indep`), so the
left multiplication by a diagonal matrix unit `e(a, i, i)` has trace the width of its block:

* `FrobCode.muCoeff_mul_muCols`: a coefficient matrix `V` with `muCols V = 1` also has `V muCols = 1`;
* `FrobCode.counit_muCol_diag`: **`ε(e(a, i, i)) = w_a`**;
* `FrobCode.width_eq_one_of_comm`: in a commutative code every block has width one;
* `FrobCode.counit_muCol_of_comm`: **every point of a commutative code has counit one**;
* `FrobCode.counit_eq_card_meetBlocks_of_comm`: **the counit of an idempotent of a commutative code is the number of
  points below it**, the blocks it meets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {K : FrobCode}

variable (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

/-- **In a commutative code every block has width one.** -/
theorem width_eq_one_of_comm (hc : ∀ u v : Matrix K.H Unit ℂ, K.m * columnTensor u v = K.m * columnTensor v u)
    (a : Fin MU.blocks) : MU.width a = 1 := by
  have hpos := MU.positive a
  by_contra hne
  have h2 : 1 < MU.width a := by omega
  let o : Fin (MU.width a) := ⟨0, hpos⟩
  let l : Fin (MU.width a) := ⟨1, h2⟩
  have hol : o ≠ l := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [o, l])
  have e1 : K.m * columnTensor (muCol MU a o l) (muCol MU a l o) = muCol MU a o o := by
    rw [MU.same]
    simp [muCol]
  have e2 : K.m * columnTensor (muCol MU a l o) (muCol MU a o l) = muCol MU a l l := by
    rw [MU.same]
    simp [muCol]
  have e3 : muCol MU a o o = muCol MU a l l := by rw [← e1, ← e2, hc]
  have e4 : K.m * columnTensor (muCol MU a o o) (muCol MU a l l) = 0 := by
    rw [MU.same, ite_eq_right_of_eq_false _ _ (eq_false hol)]
  rw [← e3, MU.same, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at e4
  exact MU.nonzero a o o e4
