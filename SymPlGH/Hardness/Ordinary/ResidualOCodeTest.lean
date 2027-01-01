module

public import SymPlGH.Hardness.Ordinary.ResidualOCodeChart
public import SymPlGH.Hardness.Ordinary.ClassLevelAccess

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossed test on the outer code at the top level

`OCodeTestStatement`: at a level with access to a nonhard host, for a
Hadamard symmetric class interaction `H`, an equivalence `X` of uniform width
`a` whose column dual `E = D(X)` has uniform width `e`, `a e = q`, `X ⊆ E`,
with the class averages of `X` and `E` and the indicators `a · avg X`,
`e · avg E` available, every available symmetric positive semidefinite
nonnegative `Y` has class sums `N(z, z') = outerSumR E Y z z'` with the
rank-one equation `N(z, z') N(z', z) = N(z, z) N(z', z')` at nonzero entries.

`exactOCrossedTest_of`: the statement at the top level of the chart (access
`levelAccess_exactAdjoinable`, `X` the code `E` of the chart, whose dual is
the code `O`) gives `ExactOCrossedTest C`: a nonnegative positive
semidefinite class actual `Y` divided by a nonzero entry is exact adjoinable,
and the equation is homogeneous.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix Classical

/-- **The crossed test on the outer code** at a level with access to a
nonhard host. -/
def OCodeTestStatement : Prop :=
  ∀ {h : ℕ} (host : Presentation h), ¬ IsTuringHard host →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHadamard),
      (∀ i j, H i j = H j i) → ∀ (Av : Matrix ι ι ℝ → Prop), LevelAccess host H Av →
      ∀ (X : Setoid ι) (a e : ℕ) (Y : Matrix ι ι ℝ), Av (matrixClassAverage X) →
        Av (matrixClassAverage (hadamardColumnDual H hH X)) →
        Av ((a : ℝ) • matrixClassAverage X) →
        Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)) →
        ClassAverageWidth X a → ClassAverageWidth (hadamardColumnDual H hH X) e →
        a * e = Fintype.card ι → X ≤ hadamardColumnDual H hH X →
        Av Y → Y.IsSymm → Y.PosSemidef → (∀ u v, 0 ≤ Y u v) →
        ∀ z z', outerSumR (hadamardColumnDual H hH X) Y z z' ≠ 0 →
          outerSumR (hadamardColumnDual H hH X) Y z z' * outerSumR (hadamardColumnDual H hH X) Y z' z =
            outerSumR (hadamardColumnDual H hH X) Y z z * outerSumR (hadamardColumnDual H hH X) Y z' z'

/-- The outer sum is homogeneous in the matrix. -/
theorem outerSumR_smul {ι : Type} [Fintype ι] (E : Setoid ι) (Y : Matrix ι ι ℝ) (c : ℝ) (z z' : ι) :
    outerSumR E (fun a b => c * Y a b) z z' = c * outerSumR E Y z z' := by
  unfold outerSumR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

open NoPump

/-- **The exact crossed test on the outer code of a separated chart**, from
the crossed test at a level. -/
theorem exactOCrossedTest_of (stmt : OCodeTestStatement) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) : ExactOCrossedTest C := by
  intro Y hY nn psd i j hne
  -- a nonzero entry
  obtain ⟨u, v, huv⟩ : ∃ u v, Y u v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold physOuterAvg
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hall u v]
  set c : ℝ := (Y u v)⁻¹ with hc
  have cpos : 0 < c := inv_pos.mpr (lt_of_le_of_ne (nn u v) (Ne.symm huv))
  set Y' : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => c * Y a b with hY'
  have av : ExactAdjoinable L Y' := exactAdjoinable_normalised hY nn huv
  have symm : Y.IsSymm := psd.isHermitian.isSymm
  have symm' : Y'.IsSymm := by
    unfold Matrix.IsSymm
    ext a b
    rw [Matrix.transpose_apply]
    show c * Y b a = c * Y a b
    rw [symm.apply a b]
  have psd' : Y'.PosSemidef := by
    have : Y' = c • Y := by ext a b; simp [hY']
    rw [this]
    exact psd.smul cpos.le
  have nn' : ∀ a b, 0 ≤ Y' a b := fun a b => mul_nonneg cpos.le (nn a b)
  have run := stmt P nh L.core core_isHadamard core_symm_apply (ExactAdjoinable L)
    (levelAccess_exactAdjoinable L) (eSetoid C) C.h (C.h * C.s * 2 ^ C.e) Y'
  rw [dual_eSetoid C] at run
  have key := run (exactAdjoinable_average_e hX C) (exactAdjoinable_average_o hX C)
    (exactAdjoinable_scaled_e hX C) (exactAdjoinable_scaled_o hX C) (width_eSetoid C)
    (width_oSetoid C) (card_eq_width_mul C) (eSetoid_le_oSetoid C) av symm' psd' nn'
    (outerRep C i) (outerRep C j)
  simp only [hY', outerSumR_smul, ← physOuterAvg_eq_outerSumR] at key
  have hc0 : c ≠ 0 := cpos.ne'
  have := key (mul_ne_zero hc0 hne)
  have e : c * c * (physOuterAvg C Y i j * physOuterAvg C Y j i) =
      c * c * (physOuterAvg C Y i i * physOuterAvg C Y j j) := by
    linear_combination this
  exact mul_left_cancel₀ (mul_ne_zero hc0 hc0) e

end SymPlGH.Hardness.Ordinary
