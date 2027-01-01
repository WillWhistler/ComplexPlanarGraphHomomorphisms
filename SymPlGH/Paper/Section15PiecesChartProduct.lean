module

public import SymPlGH.Paper.Section15PiecesChartLinearity
public import SymPlGH.Paper.Section15PiecesChartExchange

/-!
# The product on the numbered lift acts by composition
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H]

/-- The lifted product on basis elements. Move the second numbering left
through the first slice, then multiply the two numberings and the two slices. -/
def liftChartPair (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ)
    (μ : Matrix H (H × H) ℂ) (i : Λ) (h : H) (n : Λ) (l : H) : Λ × H → ℂ :=
  ∑ r, ∑ t, Q.cinv (r,t) (h,n) • chartPure (fun a => A.mul a (i,r)) (fun j => μ j (t,l))

/-- Bilinear extension of the product on basis elements. -/
def liftChartProduct (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ) (μ : Matrix H (H × H) ℂ)
    (a b : Λ × H → ℂ) : Λ × H → ℂ :=
  ∑ i, ∑ h, ∑ n, ∑ l, (a (i,h) * b (n,l)) • liftChartPair A Q μ i h n l

/-- The product of two elementary actions. -/
theorem liftChart_pair_mul (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (Q : RefPassage Λ H ℂ) (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)
    (μ : Matrix H (H × H) ℂ) (hb : ∀ t l, B t * B l = ∑ j, μ j (t,l) • B j)
    (i : Λ) (h : H) (n : Λ) (l : H) :
    ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B h)) *
      ((leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B l)) =
        liftChart A P B (liftChartPair A Q μ i h n l) := by
  have hprod (r : Λ) :
      leftMulR A (Pi.single i 1) * leftMulR A (Pi.single r 1) =
        leftMulR A (fun a => A.mul a (i,r)) := by
    rw [← leftMulR_regAlgProd _ hA]
    congr 1
    ext a
    simp [regAlgProd, Pi.single_apply]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (passedSlice P (B h)),
    passedSlice_exchange A hA hmu P hL hU Q B hnat]
  simp only [liftChartPair, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [liftChart_pure A hA hmu P hL hU B, ← hb, passedSlice_mul,
    ← Matrix.mul_assoc _ _ (passedSlice P (B t)), ← Matrix.mul_kronecker_mul,
    hprod, Matrix.one_mul, Matrix.mul_assoc]

/-- The right-linear extension of the slices is multiplicative on the whole
numbered lift, before restriction to a summand or to a piece. -/
theorem liftChart_mul (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (Q : RefPassage Λ H ℂ) (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)
    (μ : Matrix H (H × H) ℂ) (hb : ∀ t l, B t * B l = ∑ j, μ j (t,l) • B j)
    (a b : Λ × H → ℂ) :
    liftChart A P B a * liftChart A P B b = liftChart A P B (liftChartProduct A Q μ a b) := by
  have expand (v) : liftChart A P B v =
      ∑ i, ∑ h, v (i,h) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        passedSlice P (B h)) := balancedCore_chartSliceSum A hA hmu P hL hU B v
  rw [expand a, expand b]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [liftChartProduct, map_sum, map_smul, Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul,
    liftChart_pair_mul A hA hmu P hL hU Q B hnat μ hb]

end SymPlGH.Paper.Section15Steps

