module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord

/-!
# The adjoint of the action of a word of bundles

Taking adjoints reverses the first letter and the remaining word.
The crossing restores their order after the adjoint coefficients
of the remaining word have passed through the wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Y H W T : Type} [Fintype Y] [Fintype H] [Fintype W]

/-- Apply the two adjoint matrices, then pass the remaining word through
the first letter. -/
def chartWordStar (X : Matrix (H × W) (W × H) ℂ) (A : Matrix H H ℂ) (S : Matrix W W ℂ) :
    Matrix (H × W) (H × W) ℂ :=
  fun j p => ∑ t, ∑ m, S t p.2 * A m p.1 * X (j.1, j.2) (t, m)

/-- The slices of the enlarged word respect the adjoint given by the crossing. -/
theorem chartWord_slice_star (B : H → Matrix Y Y ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ)
    (ρ : W → Matrix T T ℂ) (X : Matrix (H × W) (W × H) ℂ) (A : Matrix H H ℂ) (S : Matrix W W ℂ)
    (hnat : PassReaderNatural Pw X B)
    (hB : ∀ l, (B l)ᴴ = ∑ j, A j l • B j) (hρ : ∀ w, (ρ w)ᴴ = ∑ t, S t w • ρ t)
    (hsP : ∀ y k, ∑ j, S j k • passageBlock Pw y j = ∑ x, S y x • (passageBlock Pw x k)ᴴ)
    (p : H × W) :
    (wordSlice B Pw ρ p)ᴴ = ∑ j, chartWordStar X A S j p • wordSlice B Pw ρ j := by
  have hs (y : W) :
      ∑ x, ((passageBlock Pw x p.2)ᴴ * (B p.1)ᴴ) ⊗ₖ (S y x • ρ y) =
        ∑ t, S t p.2 • ((passageBlock Pw y t * (B p.1)ᴴ) ⊗ₖ ρ y) := by
    have h := congrArg (fun Z => (Z * (B p.1)ᴴ) ⊗ₖ ρ y) (hsP y p.2).symm
    simpa only [Matrix.sum_mul, Matrix.smul_mul, sum_kronecker', Matrix.smul_kronecker,
      Matrix.kronecker_smul] using h
  have hn (y t : W) (m : H) : passageBlock Pw y t * B m =
      ∑ j : H × W, X j (t, m) • (B j.1 * passageBlock Pw y j.2) := by
    rw [hnat, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hcross (t : W) (m : H) :
      ∑ y, (passageBlock Pw y t * B m) ⊗ₖ ρ y = ∑ j, X j (t, m) • wordSlice B Pw ρ j := by
    simp only [hn, sum_kronecker', Matrix.smul_kronecker, wordSlice, Finset.smul_sum]
    exact Finset.sum_comm
  calc
    _ = ∑ y, ∑ t, S t p.2 • ((passageBlock Pw y t * (B p.1)ᴴ) ⊗ₖ ρ y) := by
      simp only [wordSlice, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_mul, hρ, kronecker_sum']
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => hs y
    _ = ∑ t, ∑ m, (S t p.2 * A m p.1) • (∑ y, (passageBlock Pw y t * B m) ⊗ₖ ρ y) := by
      simp only [hB, Matrix.mul_sum, Matrix.mul_smul, sum_kronecker', Matrix.smul_kronecker,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [hcross, chartWordStar, Finset.smul_sum, Finset.sum_smul, smul_smul]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end SymPlGH.Paper.Section15Steps
