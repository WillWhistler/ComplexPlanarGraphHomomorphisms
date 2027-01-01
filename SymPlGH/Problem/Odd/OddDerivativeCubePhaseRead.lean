module

public import SymPlGH.Problem.Odd.OddDerivativeCubeSaturation

/-!
# Exact private-corner phase read

The corner signs choose the conjugate of the forward third
difference, with a unit phase at the two exposed corners.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Core
open scoped Classical BigOperators ComplexConjugate

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The six signed private-corner phases have the exact conjugated
sum for the forward-difference convention. -/
theorem sum_privateCornerPhases (w : A → Circle) (c x : A) :
    (∑ a : A, ∑ b : A,
      conj (w (x+a) : ℂ) * conj (w (x+b) : ℂ) * (w (x+a+b) : ℂ) *
        (w (x+a+c) : ℂ) * (w (x+b+c) : ℂ) * conj (w (x+a+b+c) : ℂ)) =
      (conj (w x : ℂ) * (w (x+c) : ℂ)) * conj (derivativeCubeSum w c x) := by
  simp only [derivativeCubeSum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have identity :
      (w (x+a))⁻¹ * (w (x+b))⁻¹ * w (x+a+b) * w (x+a+c) * w (x+b+c) * (w (x+a+b+c))⁻¹ =
        ((w x)⁻¹ * w (x+c)) * (groupSecondDerivative (fun y => w (y+c) / w y) a b x)⁻¹ := by
    apply Circle.coe_injective
    simp only [groupSecondDerivative,Circle.coe_inv,Circle.coe_mul,Circle.coe_div]
    field_simp
  change _ = (conj (w x : ℂ) * (w (x+c) : ℂ)) *
    conj ((groupSecondDerivative (fun y => w (y+c) / w y) a b x : Circle) : ℂ)
  simpa only [Circle.coe_mul,Circle.coe_inv_eq_conj] using
    congrArg (fun u : Circle => (u : ℂ)) identity

end SymPlGH.TwoSorted
