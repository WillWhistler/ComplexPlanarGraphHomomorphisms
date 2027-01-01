module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import SymPlGH.Core.Boolean.BooleanQuadraticBlocks

/-!
# Exact character of a mod-four Boolean quadratic phase

The supplied root `ι` with `ι² = -1` turns addition in `ℤ/4ℤ`
into multiplication in the output ring. Its even subgroup becomes the
Boolean sign character. These identities connect the full-polar
pivot formulas to exact one-variable and hyperbolic Gauss blocks.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {K : Type*} [CommRing K]

/-- The fourth-root phase character is additive: `ι^{a + b} = ι^a ι^b`. -/
theorem fourthPhase_add
    (ι : K) (hι : ι ^ 2 = -1)
    (a b : ZMod 4) :
    fourthPhase ι (a + b) =
      fourthPhase ι a * fourthPhase ι b := by
  have hfour : ι ^ 4 = 1 := by
    calc
      ι ^ 4 = (ι ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hι]; ring
  simp only [fourthPhase, ZMod.val_add,
    ← pow_eq_pow_mod _ hfour, ← pow_add]

/-- The fourth-root phase of the even lift of a bit is the Boolean sign of the bit. -/
theorem fourthPhase_evenLift
    (ι : K) (hι : ι ^ 2 = -1)
    (bit : ZMod 2) :
    fourthPhase ι (evenLift bit) =
      booleanSign (K := K) bit := by
  fin_cases bit
  · change fourthPhase ι 0 =
      booleanSign (K := K) (0 : ZMod 2)
    simp [booleanSign]
  · change fourthPhase ι 2 =
      booleanSign (K := K) (1 : ZMod 2)
    simpa [booleanSign] using fourthPhase_two ι hι

/-- The fourth-root phase of `z4OfF2 a * value` is `1` if `a = 0`, and the phase of `value`
    otherwise. -/
theorem fourthPhase_z4OfF2_mul
    (ι : K) (a : ZMod 2) (value : ZMod 4) :
    fourthPhase ι (z4OfF2 a * value) =
      if a = 0 then 1 else fourthPhase ι value := by
  fin_cases a
  · change fourthPhase ι (0 * value) =
      if (0 : ZMod 2) = 0 then 1 else fourthPhase ι value
    simp
  · change fourthPhase ι (1 * value) =
      if (1 : ZMod 2) = 0 then 1 else fourthPhase ι value
    simp

namespace BooleanModFourQuadratic

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- Character-valued polarization of the complete mod-four phase. -/
theorem character_polar
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (x y : V) :
    fourthPhase ι (Q (x + y)) =
      fourthPhase ι (Q x) *
        fourthPhase ι (Q y) *
          booleanSign (K := K) (C x y) := by
  rw [Q.polar, fourthPhase_add ι hι,
    fourthPhase_add ι hι,
    fourthPhase_evenLift ι hι]

end BooleanModFourQuadratic

end SymPlGH.Core
