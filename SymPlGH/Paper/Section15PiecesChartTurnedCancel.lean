module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep

/-!
# Lemma 15.75 · Cancellation of the two exchanges at a passing word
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
  [Fintype Λ] [Fintype T] [DecidableEq T]

private theorem chart_sum_four {M : Type} [AddCommMonoid M] (f : I → W → W → I → M) :
    (∑ i, ∑ j, ∑ a, ∑ t, f i j a t) = ∑ a, ∑ t, ∑ i, ∑ j, f i j a t := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ t, f i j a t := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ t, f i j a t := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ t, ∑ j, f i j a t :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The two coefficient exchanges cancel when the word is contracted. -/
theorem chart_turn_cancel (D : I → Matrix Y Y ℂ) (B : W → Matrix Y Y ℂ)
    (L : I → Matrix Λ Λ ℂ) (K : W → Matrix (Λ × T) (Λ × T) ℂ)
    (U : Matrix (I × W) (W × I) ℂ)
    (hD : ∀ i j, D i * B j = ∑ a, ∑ t, U (i,j) (a,t) • (B a * D t))
    (hK : ∀ a t, K a * (L t ⊗ₖ (1 : Matrix T T ℂ)) =
      ∑ i, ∑ j, U (i,j) (a,t) • ((L i ⊗ₖ (1 : Matrix T T ℂ)) * K j)) :
    (∑ i, D i ⊗ₖ (L i ⊗ₖ (1 : Matrix T T ℂ))) * (∑ j, B j ⊗ₖ K j) =
    (∑ j, B j ⊗ₖ K j) * (∑ i, D i ⊗ₖ (L i ⊗ₖ (1 : Matrix T T ℂ))) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, hD, hK,
    sum_kronecker_place, kronecker_sum_place, Matrix.smul_kronecker, Matrix.kronecker_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact chart_sum_four (fun i j a t =>
    U (i,j) (a,t) • ((B a * D t) ⊗ₖ ((L i ⊗ₖ (1 : Matrix T T ℂ)) * K j)))

end SymPlGH.Paper.Section15Steps

