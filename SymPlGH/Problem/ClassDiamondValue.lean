module

public import SymPlGH.Problem.PoweredColumnCycle
public import SymPlGH.Problem.ClassDiamondAgreement

/-!
# Evaluation of a class diamond

The chord selects a common powered-column class. After that selection
the cross arms give the squared modulus of the restricted row pairing.
A unitary local Hadamard description turns each pairing into an
indicator for the corresponding row partition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical Matrix

/-- The ordinary row pairing restricted to one column class. -/
def classRowPairing {L R W : Type} [Fintype R]
    (H : Matrix L R ℂ) (classOf : R → W) (w : W) (a b : L) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => classOf x = w), H a x * star (H b x)

private theorem sum_classPairProduct {R W : Type} [Fintype R] [Fintype W]
    (classOf : R → W) (f : R → ℂ) (scalar : ℂ) :
    (∑ x, ∑ y, (if classOf x = classOf y then scalar else 0) * (f x * star (f y))) =
      scalar * ∑ w, (∑ x ∈ Finset.univ.filter (fun x => classOf x = w), f x) *
        star (∑ y ∈ Finset.univ.filter (fun y => classOf y = w), f y) := by
  let part (w : W) := Finset.univ.filter (fun x => classOf x = w)
  have regroup : (∑ x, ∑ y ∈ part (classOf x), f x * star (f y)) =
      ∑ w, (∑ x ∈ part w, f x) * star (∑ y ∈ part w, f y) := by
    rw [← Finset.sum_fiberwise Finset.univ classOf (fun x => ∑ y ∈ part (classOf x), f x * star (f y))]
    apply Finset.sum_congr rfl
    intro w _
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have inPart : classOf x = w := (Finset.mem_filter.mp hx).2
    rw [inPart, Finset.mul_sum]
  rw [← regroup]
  simp only [Finset.mul_sum, part, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases same : classOf x = classOf y
  · simp [same]
  · simp [same, Ne.symm same]

/-- An indicator chord gives the sum of squares of the original
restricted row pairings, with the original chord's scalar. -/
theorem classDiamondFieldKernel_embed_pairings
    {L R W K : Type} [Fintype R] [Fintype W] [CommSemiring K]
    (φ : K →+* ℂ) (A : Matrix L R K) (S : Matrix R R K) (H : Matrix L R ℂ)
    (read : ∀ a x, φ (A a x) = H a x) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ a x, H a x ^ period = 1) (classOf : R → W) (scalar : ℂ)
    (chord : ∀ x y, φ (S x y) = if classOf x = classOf y then scalar else 0)
    (a b : L) :
    φ (oppositeDiamondFieldKernel period A S a b) =
      scalar * ∑ w, classRowPairing H classOf w a b * star (classRowPairing H classOf w a b) := by
  let f (x : R) := H a x * star (H b x)
  have inverse (i : L) (x : R) : H i x ^ (period - 1) = star (H i x) :=
    (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ period positive (torsion i x)).symm
  calc
    _ = ∑ x, ∑ y, (if classOf x = classOf y then scalar else 0) * (f x * star (f y)) := by
      simp only [oppositeDiamondFieldKernel, map_sum, map_mul, map_pow, read, inverse, chord,
        f, star_mul, star_star]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
      ring
    _ = _ := sum_classPairProduct classOf f scalar

end SymPlGH.TwoSorted
