module

public import SymPlGH.Core.Checkerboard.CheckerboardCurrentChartGram
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction

/-!
# Unitary passages on a supported checkerboard current

Row and column Grams give the two chart isometries. The
common range supplies a unitary between the two charts.
The old packet passage is unitary by its block resolutions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {C M : Type} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]

omit [Fintype M] in
/-- The left chart is the right chart after exchanging the
matrix coordinates and the two factors of its input. -/
theorem checkerboardCurrentLeftChart_isometry_of_rowGram
    {scale : ℂ} (live : scale ≠ 0) (J : Matrix (C × C) M ℂ)
    (gram : ∀ a g h, (∑ b, star (J (a,b) g) * J (a,b) h) =
      if g = h then (star scale * scale)⁻¹ else 0) :
    (checkerboardCurrentLeftChart scale J)ᴴ * checkerboardCurrentLeftChart scale J = 1 := by
  let flip := Equiv.prodComm C C
  let slots := Equiv.prodComm C M
  let K := J.submatrix flip id
  let R := checkerboardCurrentRightChart scale K
  have right : Rᴴ * R = 1 := checkerboardCurrentRightChart_isometry_of_columnGram live K gram
  have left : checkerboardCurrentLeftChart scale J = R.submatrix flip slots := by
    ext ⟨a,b⟩ ⟨c,g⟩
    rfl
  rw [left,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,right,Matrix.submatrix_one_equiv]

/-- The chart transition is unitary when the two lifts are
isometries onto the same occupied range. -/
theorem checkerboardCurrentOppositePassage_unitary (scale : ℂ) (J : Matrix (C × C) M ℂ)
    (leftIso : (checkerboardCurrentLeftChart scale J)ᴴ * checkerboardCurrentLeftChart scale J = 1)
    (rightIso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (range : ∀ v : C × M → ℂ, ∃ u : M × C → ℂ,
      checkerboardCurrentRightChart scale J *ᵥ u = checkerboardCurrentLeftChart scale J *ᵥ v) :
    let T := checkerboardCurrentOppositePassage scale J
    Tᴴ * T = 1 ∧ T * Tᴴ = 1 := by
  let T := checkerboardCurrentOppositePassage scale J
  let R := checkerboardCurrentRightChart scale J
  let L := checkerboardCurrentLeftChart scale J
  have slide : R * T = L := checkerboardCurrentOppositePassage_chart scale J rightIso range
  have square : (R * T)ᴴ * (R * T) = Tᴴ * T := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Tᴴ,← Matrix.mul_assoc Rᴴ R,rightIso,Matrix.one_mul]
  have iso : Tᴴ * T = 1 := by rw [← square,slide,leftIso]
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm C M)).mp iso⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The row block products kill distinct input colours. The
remaining diagonal block is the column sum of projections. -/
theorem CheckerboardBlockProjections.unitary {pass : Matrix (X × C) (C × X) ℂ}
    (blocks : CheckerboardBlockProjections pass) : passᴴ * pass = 1 ∧ pass * passᴴ = 1 := by
  have iso : passᴴ * pass = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have entry (x : C) (k : X) : star (pass (k,x) (a,i)) = passageBlock pass x a i k :=
      congrArg (fun A : Matrix X X ℂ => A i k) (blocks.hermitian x a)
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Matrix.conjTranspose_apply,entry]
    change (∑ x, (passageBlock pass x a * passageBlock pass x b) i j) = _
    simp only [blocks.rowProduct]
    by_cases same : a = b
    · subst b
      have sum := congrArg (fun A : Matrix X X ℂ => A i j) (blocks.columnSum a)
      simpa only [Matrix.sum_apply,ite_true,Matrix.one_apply,Prod.mk.injEq,true_and] using sum
    · simp [same]
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm C X)).mp iso⟩

end SymPlGH.CopyPartition
