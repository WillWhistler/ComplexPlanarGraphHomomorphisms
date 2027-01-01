module

public import SymPlGH.Core.Native.NativeOwnerNaturality
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Batteries.Linter.Simp
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.TypeStar

/-!
# Complete a fixed old coupon by closing the reader's genuine cup

The second reader receives the state obtained by bending the
first reader. The closing map uses the same exact pairing as the
cup and preserves the two whole-boundary passage equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory ExactPairing FixedReference PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {A M B Y : C} [ExactPairing A M]

/-- Read both vacua through the second reader and the evaluation
of the first current against its dual. -/
def completeCoupon (J : B ⟶ Y ⊗ M) : B ⊗ A ⟶ Y :=
  J ▷ A ≫ (α_ Y M A).hom ≫ Y ◁ ε_ A M ≫ (ρ_ Y).hom

variable {host : Bool → C} {a : Passages host A} {m : Passages host M}
    {b : Passages host B} {y : Passages host Y}

/-- Both passage squares follow from the second reader's two
squares and the genuine evaluation's two squares. -/
theorem completeCoupon_natural (J : B ⟶ Y ⊗ M)
    (reader : Natural b (pair y m) J)
    (evaluation : Natural (pair m a) (unit host) (ε_ A M)) :
    Natural (pair b a) y (completeCoupon J) := by
  have first : Natural (pair b a) (pair (pair y m) a) (J ▷ A) := by
    simpa only [tensorHom_id] using natural_tensor reader (natural_id a)
  have close : Natural (pair y (pair m a)) (pair y (unit host)) (Y ◁ ε_ A M) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id y) evaluation
  exact natural_comp first (natural_comp (natural_associator y m a)
    (natural_comp close (natural_rightUnitor y)))

end SymPlGH.NativeOwner
