module

public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Exchange of two actions through their reads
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

set_option quotPrecheck false
set_option hygiene false
variable {q : ℕ} {X Y L N : Type} [Fintype X] [Fintype Y] [Fintype L] [Fintype N]

local notation "O" => Matrix (Fin q) (Fin q) ℂ
local notation "E" => Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ
local notation "I" => (1 : Matrix (Fin q) (Fin q) ℂ)

/-- The value of the product on the host, followed by the two reads on
the incoming wire. The two reads may be for different lifts. -/
def chartMixedValue (A : X → Y → E) (R : X → O) (S : Y → O) : E :=
  ∑ x, ∑ y, A x y * ((R x * S y) ⊗ₖ I)

theorem chart_mixed_mul {Z W : Type} [Fintype Z] [Fintype W]
    (a : X → E) (b : Y → E) (R : X → O) (S : Y → O)
    (A : X → Y → E) (c : X → X → Y → Z → W → ℂ) (w : Z → W → E)
    (hp : ∀ x y, (R x ⊗ₖ I) * b y =
      ∑ k, ∑ z, ∑ i, c x k y z i • (w z i * (R k ⊗ₖ I)))
    (hf : ∀ k y, A k y = ∑ x, ∑ z, ∑ i, c x k y z i • (a x * w z i)) :
    (∑ x, a x * (R x ⊗ₖ I)) * (∑ y, b y * (S y ⊗ₖ I)) =
      chartMixedValue A R S := by
  have e (x y) : a x * (R x ⊗ₖ I) * (b y * (S y ⊗ₖ I)) =
      ∑ k, ∑ z, ∑ i, c x k y z i • (a x * w z i * ((R k * S y) ⊗ₖ I)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R x ⊗ₖ _), hp]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [chartMixedValue, hf, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, e]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  rfl

private theorem chart_pair_sum_comm {A B C D T : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid T] (f : A → B → C → D → T) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ab : A × B => fun cd : C × D => f ab.1 ab.2 cd.1 cd.2)
  simpa only [Fintype.sum_prod_type] using e

/-- Contract host exchange and read exchange against one another. -/
theorem chart_mixed_exchange (A : X → Y → E) (A' : Y → X → E)
    (R : L → X → O) (S : N → Y → O) (D : Matrix (N × L) (L × N) ℂ)
    (C : Matrix (Y × X) (X × Y) ℂ)
    (ha : ∀ z w, A z w = ∑ y, ∑ x, C (y,x) (z,w) • A' y x)
    (l : L) (n : N)
    (hr : ∀ y x, ∑ t, ∑ j, D (j,t) (l,n) • (S j y * R t x) =
        ∑ z, ∑ w, C (y,x) (z,w) • (R l z * S n w)) :
    chartMixedValue A (R l) (S n) =
      ∑ t, ∑ j, D (j,t) (l,n) • chartMixedValue A' (S j) (R t) := by
  calc
    _ = ∑ y, ∑ x, A' y x * ((∑ z, ∑ w, C (y,x) (z,w) • (R l z * S n w)) ⊗ₖ I) := by
      simp only [chartMixedValue, ha, Matrix.sum_mul, Matrix.smul_mul,
        ← sum_kron_const, Matrix.mul_sum, Matrix.smul_kronecker, Matrix.mul_smul]
      exact chart_pair_sum_comm _
    _ = _ := by
      simp only [← hr, chartMixedValue, ← sum_kron_const, Matrix.smul_kronecker,
        Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum]
      exact chart_pair_sum_comm _
end SymPlGH.Paper.Section15Steps

