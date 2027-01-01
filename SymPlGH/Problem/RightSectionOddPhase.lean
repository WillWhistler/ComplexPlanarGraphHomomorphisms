module

public import SymPlGH.Problem.Odd.OddBlockFiniteRawObstruction
public import SymPlGH.Problem.RightSectionOddLocalType

/-!
# Odd-phase constancy on the original paid right section

The nonconstant phase would give one actual even block with the
finite anchored frame. Its same indexed table has the square
covariance forbidden by the native primary class theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH
open scoped Classical BigOperators Matrix

/-- Enumerate the selected block's same colours for the native
run, transporting its square along the bijection. -/
theorem false_of_finiteRawType_oddFieldBlock_reindex
    (F : ExactFieldPresentation) {B : Type} [Fintype B] [DecidableEq B] {t p : ℕ} [Fact p.Prime]
    (A : Matrix B B F.K) (positive : 0 < Fintype.card B) (even : Even (Fintype.card B)) (odd : Odd p)
    (degree : ℕ) (degreePositive : 0 < degree)
    (roots : ∀ i j, A i j ^ (2 ^ t * p : ℕ) = 1) (diag : ∀ i, A i i = 1)
    (hadamard : (A.map F.complexEmbedding).IsHadamard)
    (actions : OddFieldBlockActions (A.map F.complexEmbedding) (2 ^ t) p)
    (frame : ∀ word : Fin 2 → Bool, (projectiveRay F.K '' anchoredLocalBlockTensors A degree word).Finite) : False := by
  let colour := Fintype.equivFin B
  let M := Matrix.reindex colour colour A
  let S := A.map F.complexEmbedding
  have along (i j : Fin (Fintype.card B)) : (M.map F.complexEmbedding) i j = S (colour.symm i) (colour.symm j) := rfl
  have square (i j : Fin (Fintype.card B)) :
      ((M.map F.complexEmbedding) ^ 2) i j = (S ^ 2) (colour.symm i) (colour.symm j) := by
    rw [pow_two,pow_two,Matrix.mul_apply,Matrix.mul_apply]
    exact Fintype.sum_equiv colour.symm _ _ fun k =>
      congrArg₂ (· * ·) (along i k) (along k j)
  have transported : OddFieldBlockActions (M.map F.complexEmbedding) (2 ^ t) p := by
    refine ⟨fun e div i j => actions.oddSymmetric e div _ _,fun e div i j => actions.evenHermitian e div _ _,?_⟩
    obtain ⟨c,live,read⟩ := actions.square
    exact ⟨c,live,fun e one two i j => by
      rw [along,square]
      exact read e one two _ _⟩
  exact false_of_finiteRawType_oddFieldBlock F M positive even odd degree degreePositive
    (fun i j => roots (colour.symm i) (colour.symm j)) (fun i => diag (colour.symm i))
    (hadamard.reindex colour colour) transported
    (fun word => finite_anchoredLocalBlockRays_relabel colour A degree word (frame word))

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q m n s : ℕ}
    (D : TwinPhaseCompletionData F l r q q)
    (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
    (row column : Fin q ≃ Fin m × Fin n)
    (sector : Fin m) (number : Fin s ≃ {j // D.rightFactorLabel column j = sector})
    (t discardedPeriod : ℕ) (discardedPositive : 0 < discardedPeriod)
    (outerRoots : ∀ i j, A i j ^ discardedPeriod = 1)

local notation "Child" => D.rightFactorSectionData A C row column sector number (2 ^ t)
  discardedPeriod discardedPositive outerRoots

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
