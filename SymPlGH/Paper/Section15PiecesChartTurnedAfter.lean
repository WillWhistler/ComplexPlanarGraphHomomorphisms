module

public import SymPlGH.Paper.Section15PiecesChartTurnedCancel
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Lemma 15.75 · Commutation with the tail action through the doubled wire
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder


variable {I W Y Λ T : Type} [Fintype I] [Fintype W] [Fintype Y]
  [DecidableEq Y] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 850000 in
/-- A piece commutes with the action of a word passing its wire. Use the expansion
of the piece on the other side of the numbering passage. -/
theorem chart_turn_after (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : cᴴ * c = 1)
    (P : Matrix (Y × W) (W × Y) ℂ) (G : Matrix (Λ × Y) (Λ × Y) ℂ)
    (D : I → Matrix Y Y ℂ) (L : I → Matrix Λ Λ ℂ) (K : W → Matrix (Λ × T) (Λ × T) ℂ)
    (U : Matrix (I × W) (W × I) ℂ)
    (hG : c * G * cᴴ = ∑ i, D i ⊗ₖ L i)
    (hD : ∀ i j w, D i * passageBlock P j w =
      ∑ a, ∑ t, U (i,j) (a,t) • (passageBlock P a w * D t))
    (hK : ∀ a t, K a * (L t ⊗ₖ (1 : Matrix T T ℂ)) =
      ∑ i, ∑ j, U (i,j) (a,t) • ((L i ⊗ₖ (1 : Matrix T T ℂ)) * K j))
    (w : W) :
    (G ⊗ₖ (1 : Matrix T T ℂ)) * afterP c P w K = afterP c P w K * (G ⊗ₖ (1 : Matrix T T ℂ)) := by
  let d := c * G * cᴴ
  let e := Equiv.prodAssoc Y Λ T
  let J := (1 : Matrix T T ℂ)
  have hg : (G ⊗ₖ J) * (cᴴ ⊗ₖ J) = (cᴴ ⊗ₖ J) * (d ⊗ₖ J) := by
    unfold d
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc cᴴ, ← Matrix.mul_assoc cᴴ, hc, Matrix.one_mul G]
  have hg' : (c ⊗ₖ J) * (G ⊗ₖ J) = (d ⊗ₖ J) * (c ⊗ₖ J) := by
    unfold d
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc (c * G), hc, Matrix.mul_one (c * G)]
  have hd : d ⊗ₖ J =
      (∑ i, D i ⊗ₖ (L i ⊗ₖ J)).submatrix e e := by
    unfold d e
    rw [hG, sum_kronecker_place, submatrix_sum']
    exact Finset.sum_congr rfl fun i _ => (kron_assoc_submatrix _ _ _).symm
  let B := (∑ j, passageBlock P j w ⊗ₖ K j).submatrix e e
  have hb : (d ⊗ₖ J) * B = B * (d ⊗ₖ J) := by
    unfold B
    rw [hd, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact congrArg (fun Z : Matrix (Y × Λ × T) (Y × Λ × T) ℂ => Z.submatrix e e)
      (chart_turn_cancel D (fun j => passageBlock P j w) L K U (fun i j => hD i j w) hK)
  change (G ⊗ₖ J) * ((cᴴ ⊗ₖ J) * B * (c ⊗ₖ J)) =
    (cᴴ ⊗ₖ J) * B * (c ⊗ₖ J) * (G ⊗ₖ J)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.mul_assoc _ (d ⊗ₖ J), hb,
    Matrix.mul_assoc _ _ (G ⊗ₖ J), hg']
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

