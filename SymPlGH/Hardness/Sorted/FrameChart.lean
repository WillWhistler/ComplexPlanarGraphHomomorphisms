module

public import SymPlGH.Hardness.Sorted.FramePositiveTests
public import SymPlGH.Problem.Positive.PositiveFullRankCubeSample

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positive tests of a closed frame from the nonnegative class

Lemma 21.5, in the form used by Theorem 28.6: for a closed frame `D` of binaries containing the
all-ones table, stable under entrywise products, and with the uniform
half Ising point in its all-ones component, the positive tests (`chart`
of `exists_tiedBinaryFrame_of_positiveTests`) follow from the
classification of the positive symmetric rational points of the
component: if each of them is in the nonnegative class, each of them is
a positive multiple of a product Ising table. The Hadamard samples
`R^n ⊙ Q` with `R` the uniform half point stay in the component, and
`exists_tensor_of_fullRank_positiveLiuMengSamples` reads the Ising form
off their classifications.

The argument is that of `positiveSymmetricTensor_of_half`
(`SymPlGH/Structure/Frame/Theorem.lean`) with the mixed frame replaced by
an arbitrary closed frame.
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.IsingProbes SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor W)
open PlanarHom.Structures
open scoped Classical Matrix

variable {d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **The positive tests from the classification of positive points**
(Lemma 21.5). -/
theorem chart_of_classify (F : ExactFieldPresentation) (D : Set (CubeMatrix d F.K))
    (hOne : frameOnes ∈ D) (entrywise : ∀ A ∈ D, ∀ B ∈ D, A ⊙ B ∈ D)
    (half : uniformHalfIsingKernel F.K d ∈ matrixAllOnesComponent D hOne)
    (classify : ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent D hOne →
      NonnegativeClass (Q.map (Rat.castHom ℝ))) :
    ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent D hOne →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y := by
  intro A positive symmetric member
  let R := uniformHalfIsingKernel ℚ d
  let S (n : ℕ) : CubeMatrix d ℚ := fun x y => R x y ^ n * A x y
  have Rmap : R.map (Rat.castHom F.K) = uniformHalfIsingKernel F.K d := by
    ext x y
    simp only [R, uniformHalfIsingKernel, Matrix.map_apply, map_prod, apply_ite, map_one, map_div₀,
      map_ofNat]
  have admitted (n : ℕ) : (S n).map (Rat.castHom F.K) ∈ matrixAllOnesComponent D hOne := by
    induction n with
    | zero =>
      have zeroS : S 0 = A := Matrix.ext fun x y => by
        change R x y ^ 0 * A x y = A x y
        rw [pow_zero, one_mul]
      rwa [zeroS]
    | succ n ih =>
      have next : (S (n + 1)).map (Rat.castHom F.K) =
          R.map (Rat.castHom F.K) ⊙ (S n).map (Rat.castHom F.K) := by
        ext x y
        change Rat.castHom F.K (R x y ^ (n + 1) * A x y) =
          Rat.castHom F.K (R x y) * Rat.castHom F.K (R x y ^ n * A x y)
        rw [pow_succ', mul_assoc, map_mul]
      rw [next, Rmap]
      exact matrixAllOnesComponent_hadamard D hOne entrywise half ih
  have Rpos (x y : Cube d) : 0 < R x y := by
    refine Finset.prod_pos fun i _ => ?_
    split <;> norm_num
  have Rsymm (x y : Cube d) : R y x = R x y := by
    unfold R uniformHalfIsingKernel
    apply Finset.prod_congr rfl
    intro i _
    by_cases same : x i = y i
    · simp only [same, ite_true]
    · rw [ite_eq_right (Ne.symm same), ite_eq_right same]
  have Rreal (x y : Cube d) : (R x y : ℝ) = tensor (fun _ => 1 / 2) x y := by
    change Rat.castHom ℝ _ = _
    simp only [R, uniformHalfIsingKernel, tensor, map_prod, apply_ite, map_one, map_div₀, map_ofNat]
    apply Finset.prod_congr rfl
    intro i _
    by_cases same : x i = y i <;> simp [same, W]
  apply exists_tensor_of_fullRank_positiveLiuMengSamples (fun _ => 1 / 2)
    (fun _ => by constructor <;> norm_num) (A.map (Rat.castHom ℝ))
    (fun x y => by change 0 < (A x y : ℝ); exact_mod_cast positive x y)
  intro n
  have classification := classify (S n)
    (fun x y => mul_pos (pow_pos (Rpos x y) _) (positive x y)) (Matrix.ext fun x y => by
      change R y x ^ n * A y x = R x y ^ n * A x y
      rw [Rsymm, show A y x = A x y from congrFun (congrFun symmetric x) y]) (admitted n)
  have readS : (S n).map (Rat.castHom ℝ) =
      fun x y => tensor (fun _ => 1 / 2) x y ^ n * (A x y : ℝ) := by
    ext x y
    change Rat.castHom ℝ (R x y ^ n * A x y) = _
    rw [map_mul, map_pow]
    exact congrArg (fun z => z ^ n * (A x y : ℝ)) (Rreal x y)
  rwa [readS] at classification

end SymPlGH.Hardness.Sorted.PumpOne
