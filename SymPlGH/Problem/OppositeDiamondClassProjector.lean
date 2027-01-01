module

public import SymPlGH.Problem.OppositeDiamondDualSupport
public import SymPlGH.Core.Matrix.MatrixClassAverageRange

/-!
# The diamond of a saturated class projector

The support of the saturated chord's diamond is its dual partition.
In the same coordinates the diamond of the class average is the
indicator of that dual partition times the ambient order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- A column pair belongs to the dual partition when its phase
ratio is constant on each original class. -/
def hadamardColumnDual (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (classes : Setoid C) :
    Setoid C where
  r i j := ∀ a b, classes.r a b → diamondColumnPhase H j i a = diamondColumnPhase H j i b
  iseqv := by
    constructor
    · intro i a b _
      unfold diamondColumnPhase
      rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a i),
        Unitary.mul_star_self_of_mem (hadamard.apply_mem b i)]
    · intro i j related a b same
      have read := congrArg star (related a b same)
      simpa only [diamondColumnPhase, star_mul, star_star, mul_comm] using read
    · intro i j k left right a b same
      have multiply (x : C) : diamondColumnPhase H j i x * diamondColumnPhase H k j x =
          diamondColumnPhase H k i x := by
        unfold diamondColumnPhase
        calc
          _ = (H x j * star (H x j)) * (H x k * star (H x i)) := by ring
          _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x j), one_mul]
      rw [← multiply a, ← multiply b, left a b same, right a b same]

/-- At a saturated width the class average's opposite diamond
is the exact unnormalised indicator of the dual partition. -/
theorem realOppositeDiamond_classAverage_eq_of_saturatedWidth
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (positive : S.PosSemidef)
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B) (onto : Function.Surjective part)
    (pullback : S = Q.submatrix part part)
    (t : ℕ) (width : ∀ b, Nat.card {x // part x = b} = t)
    (i : C) (saturated : Nat.card {j // realOppositeDiamond H S i j ≠ 0} * t = Fintype.card C)
    (j : C) :
    realOppositeDiamond H (matrixClassAverage (Setoid.ker part)) i j =
      if (hadamardColumnDual H hadamard (Setoid.ker part)).r i j then (Fintype.card C : ℝ) else 0 := by
  let classes := Setoid.ker part
  let A := matrixClassAverage classes
  let z (a : C) := diamondColumnPhase H j i a
  have cast : algebraMap ℝ ℂ = Complex.ofRealHom := rfl
  have ofDot : oppositeDiamond H A i j = star z ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ z) := by
    simpa only [cast, z, diamondColumnPhase, mul_comm] using oppositeDiamond_eq_dotProduct_mulVec H A i j
  change (oppositeDiamond H A i j).re = _
  rw [ofDot]
  by_cases same : (hadamardColumnDual H hadamard classes).r i j
  · rw [ite_eq_left same]
    have fixed : (A.map (algebraMap ℝ ℂ)) *ᵥ z = z :=
      (matrixClassAverage_map_mulVec_eq_self_iff classes z).mpr same
    rw [fixed]
    have each (a : C) : star (z a) * z a = 1 := by
      rw [mul_comm]
      change z a * (starRingEnd ℂ) (z a) = 1
      rw [Complex.mul_conj, normSq_diamondColumnPhase H hadamard, Complex.ofReal_one]
    simp only [dotProduct, Pi.star_apply, each, Finset.sum_const, Finset.card_univ, nsmul_one,
      Complex.natCast_re]
  · rw [ite_eq_right same]
    have none : realOppositeDiamond H S i j = 0 :=
      not_ne_iff.mp (fun live => same
        ((oppositeDiamond_support_iff_phasesConstant_of_saturatedWidth H hadamard S positive
          Q invertible part onto pullback t width i saturated j).mp live))
    have kernel : (A.map (algebraMap ℝ ℂ)) *ᵥ z = 0 := by
      funext a
      rw [matrixClassAverage_map_mulVec]
      have support : matrixAverageClass classes a = Finset.univ.filter (fun x => part x = part a) := by
        ext x
        simp only [mem_matrixAverageClass, Finset.mem_filter, Finset.mem_univ, true_and, classes, Setoid.ker]
        exact eq_comm
      rw [support]
      have zero : (∑ x ∈ Finset.univ.filter (fun x => part x = part a), z x) = 0 := by
        simpa only [z, diamondColumnPhase, mul_comm] using
          restrictedColumnCorrelation_eq_zero_of_diamond_zero H S positive Q invertible part onto pullback
            i j none (part a)
      rw [zero, mul_zero]
      rfl
    rw [kernel, dotProduct_zero, Complex.zero_re]

end SymPlGH.TwoSorted
