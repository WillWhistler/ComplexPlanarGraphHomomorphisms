module

public import SymPlGH.Core.Boolean.BooleanModFourDiagonalPivot

/-!
# Polar facts forced by a mod-four Boolean phase

The polar form supplied with a mod-four phase is symmetric. Its
diagonal is exactly the parity of the unary phase. These facts
justify selecting a one-variable pivot from an odd phase tag and,
when none exists, treating the full polar matrix as alternating.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- The reduction of a mod-four phase to its parity. -/
def phaseParity (value : ZMod 4) : ZMod 2 :=
  (value.val : ZMod 2)

/-- The even lift from `ZMod 2` to `ZMod 4` is injective. -/
theorem evenLift_injective : Function.Injective evenLift := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · have h02 : evenLift (0 : ZMod 2) ≠ evenLift 1 := by decide
    exact (h02 h).elim
  · have h20 : evenLift (1 : ZMod 2) ≠ evenLift 0 := by decide
    exact (h20 h).elim
  · rfl

/-- The even lift of the parity of a phase is twice the phase. -/
theorem phaseParity_evenLift (value : ZMod 4) :
    evenLift (phaseParity value) = 2 * value := by
  fin_cases value <;> decide

namespace BooleanModFourQuadratic

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- The polarization of a mod-four phase is symmetric. -/
theorem polar_symmetric
    (phase : BooleanModFourQuadratic C)
    (x y : V) : C x y = C y x := by
  apply evenLift_injective
  have hxy := phase.polar x y
  have hyx := phase.polar y x
  rw [add_comm y x, hxy] at hyx
  calc
    evenLift (C x y) =
        (phase x + phase y + evenLift (C x y)) -
          phase x - phase y := by ring
    _ = (phase y + phase x + evenLift (C y x)) -
          phase x - phase y := by rw [← hyx]
    _ = evenLift (C y x) := by ring

/-- The diagonal of the polar form is the parity of the phase. -/
theorem polar_diagonal
    (phase : BooleanModFourQuadratic C)
    (x : V) :
    C x x = phaseParity (phase x) := by
  have hxx : x + x = 0 := by
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    have h := (show
      ((1 : ZMod 2) + 1) • x = x + x by simp [add_smul])
    rw [htwo, zero_smul] at h
    exact h.symm
  have hpolar := phase.polar x x
  rw [hxx, phase.map_zero] at hpolar
  apply evenLift_injective
  rw [phaseParity_evenLift]
  have hself (t : ZMod 2) : -evenLift t = evenLift t := by
    fin_cases t <;> decide
  have hsum : phase x + phase x =
      -evenLift (C x x) := by
    exact eq_neg_of_add_eq_zero_left hpolar.symm
  rw [hself] at hsum
  simpa [two_mul] using hsum.symm

end BooleanModFourQuadratic

end SymPlGH.Core
