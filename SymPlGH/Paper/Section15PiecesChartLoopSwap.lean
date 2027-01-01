module

public import SymPlGH.Paper.Section15PairsOfLoopsProductRange
public import SymPlGH.Paper.Section15LoopsEqualizer
public import SymPlGH.Paper.Section15StepsSymmetryPassages

/-!
# Exchange of loops and the grade-zero algebra

The equalizer of the two loop actions gives the exchange law with the
grade-zero factor first. On that mixed range the crossing agrees with
its inverse. Unitarity then transports the law to the other order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem mixed_cross_transport {n : Type} [Fintype n] [DecidableEq n]
    {C A B : Matrix n n ℂ} (hC : C * Cᴴ = 1) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (ht : C * A = B * C) (hw : Cᴴ * A = C * A) :
    C * B = A * C ∧ C * C * B = B ∧ C * C * A = A := by
  have ha := congrArg Matrix.conjTranspose hw
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA] at ha
  have hb := congrArg Matrix.conjTranspose ht
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB] at hb
  have hcb : C * (B * C) = A := by
    rw [← ht, ← hw, ← Matrix.mul_assoc, hC, Matrix.one_mul]
  have h : C * B = A * C := by
    calc
      _ = C * (B * C) * Cᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, Matrix.mul_one]
      _ = _ := by rw [hcb, ha]
  refine ⟨h, ?_, ?_⟩
  · rw [Matrix.mul_assoc, h, ha, hb, ← Matrix.mul_assoc, hC, Matrix.one_mul]
  · rw [Matrix.mul_assoc, ht, hcb]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- A grade-zero factor crossing a loop interchanges the two projections. -/
theorem chart_loop_mixed_cross_rev :
    loopCross d true * (gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true) =
      (loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)) * loopCross d true := by
  let hz := GradeZeroString.ofActual d (loopWord true) (gradeZeroProj_actual d _)
  have hp := loopProj_spec d true
  exact stringCross_wireProj (loopWord true) (loopWord true) hz hz
    hp.2.2.2.2.2.2.2 hp.2.2.2.1.idempotent

private theorem chart_loop_mixed :
    let C := loopCross d true
    let A := gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true
    let B := loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)
    C * B = A * C ∧ C * C * B = B ∧ C * C * A = A := by
  have hq := gradeZeroProj_isOrth d (loopWord true)
  have hp := (loopProj_spec d true).2.2.2.1
  refine mixed_cross_transport ((stringWireA d (loopWord true)).string_unitary (loopWord true)).2
    (hq.kronecker hp).hermitian (hp.kronecker hq).hermitian (chart_loop_mixed_cross_rev d) ?_
  have hw := stringCross_twoWays (loopWord true) (loopWord true)
    (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
  have he := congrArg (· * ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)
    ⊗ₖ loopProj d true)) hw
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at he
  exact he

/-- A loop crossing a grade-zero factor interchanges the two projections. -/
theorem chart_loop_mixed_cross :
    loopCross d true * (loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)) =
      (gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true) * loopCross d true :=
  (chart_loop_mixed d).1

/-- Two crossings cancel on the loop and grade-zero factors. -/
theorem chart_loop_mixed_twice :
    loopCross d true * loopCross d true * (loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)) =
      loopProj d true ⊗ₖ gradeZeroProj d (loopWord true) :=
  (chart_loop_mixed d).2.1

theorem chart_loop_mixed_twice_rev :
    loopCross d true * loopCross d true * (gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true) =
      gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true :=
  (chart_loop_mixed d).2.2

/-- A loop equalizes the two multiplications by the grade-zero algebra. -/
theorem chart_loop_exchange_rev :
    loopMul d true * (gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true) =
      loopMul d true * loopCross d true * (gradeZeroProj d (loopWord true) ⊗ₖ loopProj d true) := by
  change _ = loopRightMul d true * _
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  simp only [← Matrix.mulVec_mulVec, ← tv_single, loop_kron_mulVec_tv]
  refine (loopProj_fixed_iff d true _).mp ?_ _ ?_
  · rw [Matrix.mulVec_mulVec, (loopProj_spec d true).2.2.2.1.idempotent]
  · rw [Matrix.mulVec_mulVec, (gradeZeroProj_isOrth d (loopWord true)).idempotent]

/-- The exchange law with a loop first and a grade-zero factor second. -/
theorem chart_loop_exchange :
    loopMul d true * (loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)) =
      loopMul d true * loopCross d true * (loopProj d true ⊗ₖ gradeZeroProj d (loopWord true)) := by
  have h := congrArg (· * loopCross d true) (chart_loop_exchange_rev d)
  rw [Matrix.mul_assoc, Matrix.mul_assoc (loopMul d true * loopCross d true),
    ← chart_loop_mixed_cross, Matrix.mul_assoc (loopMul d true) (loopCross d true),
    ← Matrix.mul_assoc (loopCross d true), chart_loop_mixed_twice] at h
  rw [Matrix.mul_assoc]
  exact h.symm

end SymPlGH.Paper.Section15Steps
