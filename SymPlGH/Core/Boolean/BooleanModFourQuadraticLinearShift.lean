module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly
public import Mathlib.Tactic

/-!
# Even linear shifts of Boolean mod-four quadratic phases

Adding the even lift of a Boolean linear form leaves the quadratic
phase's polar bilinear form unchanged.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- Add an even lift of a Boolean linear form to a mod-four quadratic
phase without changing its polar form. -/
noncomputable def BooleanModFourQuadratic.addEvenLinear
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (L : V →ₗ[ZMod 2] ZMod 2) :
    BooleanModFourQuadratic C where
  toFun x := Q x + evenLift (L x)
  polar x y := by
    rw [Q.polar, map_add, evenLift_add]
    abel

/-- Adding an even linear term `L` to `Q` gives `Q x + evenLift (L x)`. -/
@[simp] theorem BooleanModFourQuadratic.addEvenLinear_apply
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (L : V →ₗ[ZMod 2] ZMod 2) (x : V) :
    Q.addEvenLinear L x = Q x + evenLift (L x) := rfl

end SymPlGH.Core
