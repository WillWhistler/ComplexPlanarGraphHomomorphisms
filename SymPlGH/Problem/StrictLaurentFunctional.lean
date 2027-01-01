module

public import SymPlGH.Problem.CoherentMonomialSamples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Positive integer weights for strict Laurent contractions

The negative logarithm of the entry modulus is a real functional
on the free exponent coordinates. Strict contractions give
finitely many strict inequalities. Approximate inside that open
set by rational weights, then clear their common denominator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {J I : Type} [Fintype J] [Finite I]

/-- Positivity on finitely many integral vectors can be witnessed
by integral coefficients whenever real coefficients suffice. -/
theorem exists_intLaurentFunctional_of_realPositive
    (v : I → J → Multiplicative ℤ) (w : J → ℝ)
    (positive : ∀ i, 0 < ∑ j, w j * ((v i j).toAdd : ℝ)) :
    ∃ ℓ : J → ℤ, ∀ i, 0 < laurentAlongWeight ℓ (v i) := by
  let f (i : I) (u : J → ℝ) := ∑ j, u j * ((v i j).toAdd : ℝ)
  let S : Set (J → ℝ) := ⋂ i, {u | 0 < f i u}
  have openS : IsOpen S := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_finsetSum _ (fun j _ => (continuous_apply j).mul_const _))
  have liveS : S.Nonempty := ⟨w, Set.mem_iInter.mpr positive⟩
  have dense : DenseRange (fun q : J → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := dense.exists_mem_open openS liveS
  have rational (i : I) : 0 < ∑ j, (q j : ℝ) * ((v i j).toAdd : ℝ) :=
    Set.mem_iInter.mp hq i
  let D := ∏ j, (q j).den
  have dPositive : 0 < D := Finset.prod_pos (fun j _ => (q j).den_pos)
  let z (j : J) : ℤ := (q j).num * (D / (q j).den : ℕ)
  have cast (j : J) : (z j : ℝ) = (D : ℝ) * (q j : ℝ) := by
    have divides : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have read : ((D / (q j).den : ℕ) : ℝ) * ((q j).den : ℝ) = D := by
      exact_mod_cast Nat.div_mul_cancel divides
    unfold z
    rw [Int.cast_mul, Int.cast_natCast]
    rw [Rat.cast_def, show ((D / (q j).den : ℕ) : ℝ) = (D : ℝ) / (q j).den from
      (eq_div_iff (by exact_mod_cast (q j).den_pos.ne')).mpr read]
    ring
  refine ⟨z, fun i => ?_⟩
  have read : (laurentAlongWeight z (v i) : ℝ) =
      (D : ℝ) * ∑ j, (q j : ℝ) * ((v i j).toAdd : ℝ) := by
    unfold laurentAlongWeight
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, cast, mul_assoc]
  exact_mod_cast show 0 < (laurentAlongWeight z (v i) : ℝ) from by
    rw [read]
    exact mul_pos (by exact_mod_cast dPositive) (rational i)

omit [Finite I] in
/-- The exact logarithm of the modulus of a Laurent monomial. -/
theorem logNorm_laurentValue {K : Type} [Field K] (embed : K →+* ℂ)
    (z : J → Kˣ) (v : J → Multiplicative ℤ) :
    Real.log ‖embed (laurentValue z v)‖ =
      ∑ j, ((v j).toAdd : ℝ) * Real.log ‖embed (z j : K)‖ := by
  unfold laurentValue
  rw [map_prod, norm_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_zpow₀, norm_zpow, Real.log_zpow]
  · intro j _
    exact norm_ne_zero_iff.mpr ((map_ne_zero embed).mpr (zpow_ne_zero _ (z j).ne_zero))

/-- Strict modulus contractions of the supplied Laurent coordinates
give a common positive integral functional for the disc compiler. -/
theorem exists_intLaurentFunctional_of_strictNorms {K : Type} [Field K]
    (embed : K →+* ℂ) (z : J → Kˣ) (v : I → J → Multiplicative ℤ)
    (contracts : ∀ i, ‖embed (laurentValue z (v i))‖ < 1) :
    ∃ ℓ : J → ℤ, ∀ i, 0 < laurentAlongWeight ℓ (v i) := by
  refine exists_intLaurentFunctional_of_realPositive v (fun j => -Real.log ‖embed (z j : K)‖) ?_
  intro i
  have live : 0 < ‖embed (laurentValue z (v i))‖ :=
    norm_pos_iff.mpr ((map_ne_zero embed).mpr (laurentValue_ne_zero z (v i)))
  have logNegative := Real.log_neg live (contracts i)
  rw [logNorm_laurentValue] at logNegative
  convert neg_pos.mpr logNegative using 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

end SymPlGH.TwoSorted
