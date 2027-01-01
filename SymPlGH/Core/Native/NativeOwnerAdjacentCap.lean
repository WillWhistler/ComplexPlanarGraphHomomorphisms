module

public import SymPlGH.Core.Physical.PhysicalPassage
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Batteries.Linter.Simp
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.TypeStar

/-!
# Close two adjacent whole old-word ports

The dual port comes first. The operation applies the genuine
evaluation to that pair and keeps both other blocks in place.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory ExactPairing PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Evaluate the adjacent dual pair in its declared position,
retaining the two original blocks in their original order. -/
def adjacentCap {L R X Xd : C} [ExactPairing X Xd] :
    L ⊗ (Xd ⊗ (X ⊗ R)) ⟶ L ⊗ R :=
  L ◁ ((α_ Xd X R).inv ≫ (ε_ X Xd ▷ R) ≫ (λ_ R).hom)

/-- The adjacent cap is natural. -/
theorem adjacentCap_natural {host : Bool → C} {L R X Xd : C} [ExactPairing X Xd]
    (p : Passages host L) (q : Passages host R)
    (x : Passages host X) (xd : Passages host Xd)
    (cap : Natural (pair xd x) (unit host) (ε_ X Xd)) :
    Natural (pair p (pair xd (pair x q))) (pair p q) (adjacentCap (X := X) (Xd := Xd)) := by
  have pin : Natural (pair (pair xd x) q) (pair (unit host) q) (ε_ X Xd ▷ R) := by
    simpa only [tensorHom_id] using natural_tensor cap (natural_id q)
  have inside : Natural (pair xd (pair x q)) q
      ((α_ Xd X R).inv ≫ (ε_ X Xd ▷ R) ≫ (λ_ R).hom) := by
    exact natural_comp (natural_inverse (α_ Xd X R) (natural_associator xd x q))
      (natural_comp pin (natural_leftUnitor q))
  simpa only [adjacentCap,id_tensorHom] using natural_tensor (natural_id p) inside

end SymPlGH.NativeOwner
