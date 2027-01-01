module

public import SymPlGH.Core.Boolean.BooleanAlternatingPairDimension
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Boolean quadratic refinements and one hyperbolic pair

The quadratic sign in a Boolean phase is a function to `𝔽₂` whose
polar form is alternating. An independent `ℤ/4ℤ` unary phase can have
odd coefficients; it is not folded into this refinement. The pair
formula below retains the quadratic cross term exactly.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- The exact sign of a Boolean value over any commutative ring. -/
def booleanSign {K : Type*} [CommRing K] (a : ZMod 2) : K :=
  if a = 0 then 1 else -1

/-- The Boolean sign is multiplicative: `(-1)^{a + b} = (-1)^a (-1)^b`. -/
theorem booleanSign_add {K : Type*} [CommRing K]
    (a b : ZMod 2) :
    booleanSign (K := K) (a + b) =
      booleanSign (K := K) a * booleanSign (K := K) b := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl
  all_goals simp [booleanSign, show (1 : ZMod 2) + 1 = 0 by rfl]

/-- A Boolean quadratic function with supplied bilinear polarization. -/
structure BooleanQuadraticRefinement
    (B : BilinForm (ZMod 2) V) where
  toFun : V → ZMod 2
  polar : ∀ x y, toFun (x + y) = toFun x + toFun y + B x y

instance {B : BilinForm (ZMod 2) V} :
    CoeFun (BooleanQuadraticRefinement B) (fun _ => V → ZMod 2) :=
  ⟨BooleanQuadraticRefinement.toFun⟩

namespace BooleanQuadraticRefinement

/-- A Boolean quadratic refinement vanishes at zero. -/
theorem map_zero {B : BilinForm (ZMod 2) V}
    (q : BooleanQuadraticRefinement B) : q 0 = 0 := by
  have h := q.polar 0 0
  simpa using h

/-- A Boolean quadratic refinement is homogeneous for Boolean scalars. -/
theorem map_smul {B : BilinForm (ZMod 2) V}
    (q : BooleanQuadraticRefinement B)
    (a : ZMod 2) (x : V) : q (a • x) = a * q x := by
  rcases zmod_two_cases a with h | h
  · rw [h]
    simpa using q.map_zero
  · rw [h]
    simp

/-- On a hyperbolic pair plus an orthogonal remainder, the only
quadratic interaction is the product of the two pair coordinates. -/
theorem pair_formula {B : BilinForm (ZMod 2) V}
    (q : BooleanQuadraticRefinement B) (hB : B.IsAlt)
    (u v : V) (huv : B u v = 1)
    (a b : ZMod 2) (w : V)
    (hwu : B w u = 0) (hwv : B w v = 0) :
    q (a • u + b • v + w) =
      a * q u + b * q v + a * b + q w := by
  have huw : B u w = 0 := (hB.eq_iff).mpr hwu
  have hvw : B v w = 0 := (hB.eq_iff).mpr hwv
  rw [q.polar (a • u + b • v) w,
    q.polar (a • u) (b • v),
    q.map_smul a u, q.map_smul b v]
  simp [huw, hvw, huv]
  ring

end BooleanQuadraticRefinement

end SymPlGH.Core
