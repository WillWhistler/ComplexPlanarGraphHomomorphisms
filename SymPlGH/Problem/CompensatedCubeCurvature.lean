module

public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.Problem.CubeIntervalCard
public import Mathlib.Algebra.Polynomial.Div

/-!
# Curvature of the compensated cube square

A single parameter is enough to compare the lowest-degree terms of
the compensated square. Product forms in a fixed cube frame give
polynomial identities along Boolean intervals even if some sample
entries vanish. The leading terms then force the Hermitian phase
to be a diagonal gauge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

/-- The compensation removes the phase on the two outer legs of a
length-two cube path. Every differing bit contributes one power of
the common variable to a path edge. -/
def compensatedCubePathPolynomial {d : ℕ} (phase : Cube d → Cube d → ℂ)
    (x y : Cube d) : Polynomial ℂ :=
  Polynomial.C ((phase x y)⁻¹) * directedCubePathPolynomial (fun _ => 1) phase x y

/-- Under Hermitian symmetry the flat interval phase is the ratio
of a single diagonal unitary gauge. -/
theorem cubePhase_coboundary_of_intervalLaw {d : ℕ} (phase : Cube d → Cube d → ℂ)
    (unit : ∀ x y, ‖phase x y‖ = 1)
    (hermitian : ∀ x y, phase y x = star (phase x y))
    (compose : ∀ x y z, InCubeInterval x z y → phase x y = phase x z * phase z y) :
    ∃ gauge : Cube d → ℂ, (∀ x, ‖gauge x‖ = 1) ∧
      ∀ x y, phase x y = gauge x * star (gauge y) := by
  let bottom : Cube d := fun _ => false
  refine ⟨fun x => phase x bottom, fun x => unit x bottom, ?_⟩
  intro x y
  let meet : Cube d := fun j => x j && y j
  have within : InCubeInterval x meet y := by
    intro j
    cases hx : x j <;> cases hy : y j <;> simp [meet, hx, hy]
  have left : InCubeInterval x meet bottom := by
    intro j
    cases hx : x j <;> cases hy : y j <;> simp [meet, bottom, hx, hy]
  have right : InCubeInterval y meet bottom := by
    intro j
    cases hx : x j <;> cases hy : y j <;> simp [meet, bottom, hx, hy]
  have cancel : phase meet bottom * star (phase meet bottom) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', unit]
    norm_num
  calc
    phase x y = phase x meet * phase meet y := compose x y meet within
    _ = phase x meet * star (phase y meet) := by rw [hermitian y meet]
    _ = phase x bottom * star (phase y bottom) := by
      rw [compose x bottom meet left, compose y bottom meet right, star_mul]
      calc
        _ = (phase x meet * star (phase y meet)) *
            (phase meet bottom * star (phase meet bottom)) := by rw [cancel, mul_one]
        _ = _ := by ac_rfl

end SymPlGH.TwoSorted
