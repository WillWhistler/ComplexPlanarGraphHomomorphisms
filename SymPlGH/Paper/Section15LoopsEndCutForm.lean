module

public import SymPlGH.Paper.Section15LoopsProjectionShore
public import SymPlGH.Paper.Section15LoopsGradeZeroGram

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64): the projection of the loops in the printed form

With the normalisations of Step 3 (`m (Q ⊗ 1) m* = s⁻¹`, `m (Q ⊗ Q) m* = s⁻¹ Q`, `s = s_b s_{!b} = |Γ|`), the number
`t` of the projection of the loops is `t = |Γ|⁻¹` (`loopScale_eq`), the cup `𝔴 = (Q ⊗ 1) m* 𝟙` is the cup
`(Q ⊗ Q) m* 𝟙` of the grade-zero algebra (`loopCup_eq`), and

  `Λ x = |Γ| Σ 𝔴₁ (x ◁ 𝔴₂)`,

that is `Λ = |Γ| m B` with `B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)` (`loopProj_printed`): the map `Λ₀` of Step 4, "Loops".
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The order `|Γ| = s_b s_{!b}` of the grading group, the product of the numbers of the labels of the two sides. -/
abbrev gradingOrder (b : Bool) : ℕ := fineCount d b * fineCount d (!b)

theorem gradingOrder_pos (b : Bool) : 0 < gradingOrder d b :=
  Nat.mul_pos (fine_projection d b).2.2.2.2.2.2.2.2.2.1 (fine_projection d (!b)).2.2.2.2.2.2.2.2.2.1

theorem loopLeft_gram (b : Bool) :
    (loopLeft d b)ᴴ * loopLeft d b = (((gradingOrder d b : ℕ) : ℂ))⁻¹ • 1 := by
  have hQ := gradeZeroProj_isOrth' d (loopWord b)
  have e : (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
      (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))ᴴ =
      gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hQ.2, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hQ.1,
      Matrix.one_mul]
  rw [loopLeft, Matrix.conjTranspose_conjTranspose, loopLam, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (loopMul d b)ᴴ, e, ← Matrix.mul_assoc, loopMul_gram_left]

/-- **The number of the projection of the loops is `|Γ|⁻¹`**: `A* A = B* B = |Γ|⁻¹`. -/
theorem loopScale_eq (b : Bool) : ((loopScale d b : ℝ) : ℂ) = (((gradingOrder d b : ℕ) : ℂ))⁻¹ := by
  have h := (loopProj_spec d b).2.1
  rw [loopLeft_gram] at h
  have : Nonempty (stringWire d (loopWord b)) := stringWire_nonempty d (loopWord b)
  obtain ⟨z⟩ := this
  have e := congrFun (congrFun h z) z
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  exact e.symm

/-- **The cup is the cup of the grade-zero algebra**: `𝔴 = (Q ⊗ 1) m* 𝟙 = (Q ⊗ Q) m* 𝟙`. -/
theorem loopCup_eq (b : Bool) (k : stringWire d (loopWord b) × stringWire d (loopWord b)) :
    loopCup d b k = ((gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ *
      loopOnes d b) k () := by
  rw [loopMul_cup_both]
  have hQ := gradeZeroProj_isOrth' d (loopWord b)
  have e : loopLeft d b = (gradeZeroProj d (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) * (loopMul d b)ᴴ := by
    rw [loopLeft, loopLam, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hQ.2,
      Matrix.conjTranspose_one]
  rw [loopCup, e]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem loopCup_left (b : Bool) (k : stringWire d (loopWord b) × stringWire d (loopWord b)) :
    ∑ y, gradeZeroProj d (loopWord b) k.1 y * loopCup d b (y, k.2) = loopCup d b k := by
  have hQ := gradeZeroProj_isOrth' d (loopWord b)
  simp only [loopCup_eq]
  have e : (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
      ((gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ * loopOnes d b) =
      (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (loopMul d b)ᴴ * loopOnes d b := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ.1, Matrix.one_mul]
  have e2 := congrFun (congrFun e k) ()
  rw [← e2, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  try rw [Finset.sum_ite_eq]
  try simp

/-- **Step 4, "Loops", in the printed form**: `Λ = |Γ| m B`, that is `Λ x = |Γ| Σ 𝔴₁ (x ◁ 𝔴₂)`, with the cup
`𝔴 = (Q ⊗ Q) m* 𝟙` of the grade-zero algebra. -/
theorem loopProj_printed (b : Bool) :
    loopProj d b = ((gradingOrder d b : ℕ) : ℂ) • (loopMul d b * loopRight d b) := by
  have hQB : (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
      loopRight d b = loopRight d b := by
    ext k x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have e1 : ∀ y₁, ∑ y₂, (gradeZeroProj d (loopWord b) ⊗ₖ
        (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) k (y₁, y₂) * loopRight d b (y₁, y₂) x =
        gradeZeroProj d (loopWord b) k.1 y₁ * loopRight d b (y₁, k.2) x := by
      intro y₁
      rw [Finset.sum_eq_single k.2 (fun w _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hw])
        (by simp)]
      simp [Matrix.kroneckerMap_apply]
    rw [Finset.sum_congr rfl fun y₁ _ => e1 y₁]
    simp only [loopRight, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← loopCup_left d b (k.1, y), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    ring
  rw [loopProj_eq, loopScale_eq, inv_inv, loopLam, Matrix.mul_assoc, hQB]

end SymPlGH.Paper.Section15Steps
