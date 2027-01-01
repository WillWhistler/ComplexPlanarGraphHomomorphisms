module

public import SymPlGH.Paper.Section32NestedPrintedAdjoinable
public import SymPlGH.Paper.Section32CrossingTestPrinted
public import SymPlGH.Hardness.Ordinary.CrossedProfile

/-!
# Nested partitions (Lemma 32.7), printed proof

Lemma 32.7 for the problem of an ordinary presentation `P` that is not #P-hard, with the
insertable matrices the exact adjoinable class matrices (`ExactAdjoinable L`): for a saturated
partition `X` that refines `ann(X)`, with insertable class averages of `X` and `ann(X)`, and an
insertable symmetric positive semidefinite matrix `T` with nonnegative entries that vanishes between
different parts of `X`, each disc value of `T` and the matrix of its disc vectors satisfy the
rank-one equation at their nonzero entries (`crossedTests_printed`).

Proof, as printed. The sum of the disc values `ds` (`discSum`) and the matrix of the disc vectors
(`nestedProfile`, the Gram `Dᵀ D`) are insertable, symmetric, nonnegative, positive semidefinite and
constant on the parts of `ann(X)`; the crossing test (Lemma 32.5, `rankOne_psd`) gives
the rank-one equation of their sums over pairs of parts, which are `|ann(X)|²` times the matrices
(`localRankOne_of_crossing`). From `ds` to each disc value by the 2 × 2 domination step
(`nestedNorm_rankOne_of_discSum`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NestedPrinted

open Matrix SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Crossed
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Hardness.Ordinary.Chart SymPlGH.TwoSorted SymPlGH.Core
open SymPlGH.Paper.CrossingTestPrinted
open SymPlGH.GHStatement (Presentation IsTuringHard)
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q}

/-- **The crossing test for matrices constant on the parts of `ann(X)`**: such an insertable
symmetric nonnegative positive semidefinite matrix satisfies the rank-one equation at its
nonzero entries. -/
theorem localRankOne_of_crossing (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : ExactAdjoinable L Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) (psdY : Y.PosSemidef)
    (inv : ∀ z z' w, (hadamardColumnDual L.core (core_isHadamard (L := L)) X).r z z' →
      Y z' w = Y z w ∧ Y w z' = Y w z) :
    LocalRankOne Y := by
  set E := hadamardColumnDual L.core (core_isHadamard (L := L)) X
  intro z z' hne
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast width_ne_zero E e wE z
  have hsum := outerSumR_of_invariant E wE Y inv
  have hne' : outerSumR E Y z z' ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (mul_ne_zero he he) hne
  have key := rankOne_psd nonhard L X a e wX wE sat incl indX Y avY symmY nnY psdY z z' hne'
  rw [hsum, hsum, hsum, hsum] at key
  have hs : Y z' z = Y z z' := symmY.apply z z'
  rw [hs] at key
  have hee : (e : ℝ) * e * ((e : ℝ) * e) ≠ 0 := by positivity
  have : ((e : ℝ) * e * ((e : ℝ) * e)) * (Y z z' ^ 2) =
      ((e : ℝ) * e * ((e : ℝ) * e)) * (Y z z * Y z' z') := by
    linear_combination key
  exact mul_left_cancel₀ hee this

/-- **Lemma 32.7 (nested partitions)**, printed proof, at the insertable matrices of the
problem of `P`. -/
theorem crossedTests_printed_core (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (T : Matrix (Fin L.order) (Fin L.order) ℝ)
    (avX : ExactAdjoinable L (matrixClassAverage X))
    (_avE : ExactAdjoinable L (matrixClassAverage (hadamardColumnDual L.core core_isHadamard X)))
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual L.core core_isHadamard X) e)
    (sat : a * e = Fintype.card (Fin L.order)) (incl : X ≤ hadamardColumnDual L.core core_isHadamard X)
    (avT : ExactAdjoinable L T) (hT : T.IsSymm) (_psd : T.PosSemidef) (_nn : ∀ i j, 0 ≤ T i j)
    (off : ∀ y y', ¬ X.r y y' → T y y' = 0) :
    (∀ y₀, LocalRankOne (nestedNorm L.core X T y₀)) ∧ LocalRankOne (nestedProfile L.core X T) := by
  have hH := core_isHadamard (L := L)
  have hsym : ∀ i j, L.core i j = L.core j i := fun i j =>
    (congrFun (congrFun L.core_symmetric i) j).symm
  set E := hadamardColumnDual L.core hH X with hE
  have ha : a ≠ 0 := width_ne_zero X a wX ⟨0, L.order_pos⟩
  have sat' : a * e = L.order := by simpa using sat
  let J : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => if X.r u v then (1 : ℝ) else 0
  have indX : ExactAdjoinable L J := by
    have h := exactAdjoinable_natSmul avX a
    have e' : ((a : ℝ) • matrixClassAverage X) = J := by
      funext u v
      exact smul_classAverage_apply X a wX ha u v
    rwa [e'] at h
  have test := localRankOne_of_crossing nonhard L X a e wX wE sat' incl indX
  refine ⟨fun y₀ => ?_, ?_⟩
  · -- the disc values, through their sum
    have avS := exactAdjoinable_discSum X a wX avT indX
    have invS : ∀ z z' w, E.r z z' →
        discSum L.core X T z' w = discSum L.core X T z w ∧
          discSum L.core X T w z' = discSum L.core X T w z := by
      intro z z' w hz
      refine ⟨Finset.sum_congr rfl fun y _ => nestedNorm_dual_left hH hsym incl hT off y w hz,
        Finset.sum_congr rfl fun y _ => nestedNorm_dual_right hH hsym incl hT off y w hz⟩
    have rS := test (discSum L.core X T) avS (discSum_isSymm _ _ _) (discSum_nonneg _ _ _)
      (discSum_posSemidef _ _ _) invS
    intro z z' hne
    have pos : 0 < nestedNorm L.core X T y₀ z z' :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hne)
    have hds : discSum L.core X T z z' ≠ 0 := by
      refine (lt_of_lt_of_le pos ?_).ne'
      exact Finset.single_le_sum (f := fun y => nestedNorm L.core X T y z z')
        (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ y₀)
    exact nestedNorm_rankOne_of_discSum L.core X T y₀ (rS z z' hds) hne
  · -- the matrix of the disc vectors, the Gram `Dᵀ D`
    let D : Matrix (Fin L.order) (Fin L.order) ℝ := J * (nestedSquare L.core T)ᵀ
    have avD : ExactAdjoinable L D := indX.mul (exactAdjoinable_nestedSquare avT).transpose
    have hY : nestedProfile L.core X T = Dᵀ * D := nestedProfile_eq L.core X T
    rw [hY]
    refine test (Dᵀ * D) (avD.transpose.mul avD) ?_ ?_ ?_ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro u v; rw [← hY]; exact nestedProfile_nonneg u v
    · have h := Matrix.posSemidef_conjTranspose_mul_self D
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · intro u u' w hu
      rw [← hY]
      exact ⟨nestedProfile_dual_left hH hsym incl hT off w hu,
        nestedProfile_dual_right hH hsym incl hT off w hu⟩

end SymPlGH.Paper.NestedPrinted
