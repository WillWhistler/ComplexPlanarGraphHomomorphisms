module

public import SymPlGH.Evaluation.Odd.Selection.BlockPartTrace

/-!
# The dimension of the graded blocks from their number (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0` all have one
dimension `d_B`, which counts vectors in the algebra).

For a graded matching cut on one common unit component (`SuperCutAlgebra`, with `Factor`):

* `MatchingCutAlgebra.centralPart_one`, `MatchingCutAlgebra.finrank_part_zero`: the vacuum `C_0` has dimension
  `s · |ι|`, `s` the Gram scalar;
* `SuperCutAlgebra.card_mul_trace`: the graded block units have one trace, so `r · Tr p_a = |ι|`;
* `SuperCutAlgebra.finrank_superBlock_eq_of_count`: **if `δ · r = s · |ι|` then every graded block has dimension
  `δ`**, `r` the number of graded blocks; `SuperCutAlgebra.finrank_superBlock_eq_nat`: the same for a natural number
  `d` with `d · r = dim C_0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The part of the vacuum cut by `1` is the vacuum. -/
theorem centralPart_one : A.centralPart 1 = A.part 0 := by
  ext x
  rw [mem_centralPart, Matrix.one_mul]
  exact and_iff_left rfl

/-- The identity is central for the grading. -/
theorem central_one : A.grading.Central (1 : Matrix A.ι A.ι ℂ) :=
  ⟨A.one_mem, fun c _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- **The vacuum has dimension `s · |ι|`.** -/
theorem finrank_part_zero :
    (Module.finrank ℂ (A.part 0) : ℂ) = (A.gramScalar : ℂ) * (Fintype.card A.ι : ℂ) := by
  have h := A.finrank_centralPart_eq_trace A.central_one (Matrix.one_mul 1)
  rw [A.centralPart_one, Matrix.trace_one] at h
  exact h

end MatchingCutAlgebra

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- **The number of graded blocks times the trace of a graded block unit is `|ι|`.** -/
theorem card_mul_trace (a : Fin A.superBlocks.r) :
    (A.superBlocks.r : ℂ) * (A.superBlocks.p a).trace = (Fintype.card A.ι : ℂ) := by
  have h := congrArg Matrix.trace A.superBlocks.sum
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  rw [← h, Finset.sum_congr rfl fun b _ => A.superBlocks.trace_eq A.factor b a, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Every graded block has dimension `δ` when `δ` times their number is `s · |ι|`** (Lemma 15.17). -/
theorem finrank_superBlock_eq_of_count {δ : ℂ}
    (hcount : δ * (A.superBlocks.r : ℂ) = (A.gramScalar : ℂ) * (Fintype.card A.ι : ℂ)) (a : Fin A.superBlocks.r) :
    (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) = δ := by
  have hr : (A.superBlocks.r : ℂ) ≠ 0 := by
    have : 0 < A.superBlocks.r := Fin.pos a
    exact_mod_cast this.ne'
  rw [A.finrank_superBlock_eq_trace a]
  apply mul_right_cancel₀ hr
  rw [hcount, mul_assoc, mul_comm _ (A.superBlocks.r : ℂ), A.card_mul_trace a]

/-- **Every graded block has dimension `d` when `d` times their number is the dimension of the vacuum.** -/
theorem finrank_superBlock_eq_nat {d : ℕ}
    (hcount : d * A.superBlocks.r = Module.finrank ℂ (A.part 0)) (a : Fin A.superBlocks.r) :
    Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) = d := by
  have h : ((d : ℂ)) * (A.superBlocks.r : ℂ) = (A.gramScalar : ℂ) * (Fintype.card A.ι : ℂ) := by
    rw [← A.toMatchingCutAlgebra.finrank_part_zero]
    exact_mod_cast hcount
  exact_mod_cast A.finrank_superBlock_eq_of_count h a

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
