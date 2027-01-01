module

public import SymPlGH.Core.Native.NativeOwnerAdjacentCap

/-!
# Attach an old tree branch at the named port

The branch begins at its root leg. Its remaining word replaces
the parent port in the same position, using the genuine cap
at the attachment and leaving the two parent blocks in place.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory ExactPairing PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Bend the first leg of a rooted child to make its connecting
input into an ordinary map on the parent port. -/
def rootedBranch {X D Y : C} [ExactPairing D X] (child : 𝟙_ C ⟶ D ⊗ Y) : X ⟶ Y :=
  (ρ_ X).inv ≫ (tensorLeftHomEquiv (𝟙_ C) D X Y).symm child

/-- A rooted branch is the composite of the inverse right unitor, the child whiskered by `X`, the
    associator, the evaluation and the left unitor. -/
theorem rootedBranch_read {X D Y : C} [ExactPairing D X] (child : 𝟙_ C ⟶ D ⊗ Y) :
    rootedBranch child = (ρ_ X).inv ≫ X ◁ child ≫ (α_ X D Y).inv ≫
      (ε_ D X ▷ Y) ≫ (λ_ Y).hom := by
  simp only [rootedBranch,tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]

/-- Replace the one parent port in the literal word by the remaining
word of the child. Only associators place the child at that cut. -/
def attachRootedBranch {L R X D Y : C} [ExactPairing D X] (child : 𝟙_ C ⟶ D ⊗ Y) :
    L ⊗ (X ⊗ R) ⟶ L ⊗ (Y ⊗ R) :=
  L ◁ (rootedBranch child ▷ R)

/-- Rooted branches are natural. -/
theorem rootedBranch_natural {host : Bool → C} {X D Y : C} [ExactPairing D X]
    (p : Passages host X) (q : Passages host D) (r : Passages host Y)
    {child : 𝟙_ C ⟶ D ⊗ Y}
    (childNatural : Natural (unit host) (pair q r) child)
    (capNatural : Natural (pair p q) (unit host) (ε_ D X)) :
    Natural p r (rootedBranch child) := by
  have feed : Natural (pair p (unit host)) (pair p (pair q r)) (X ◁ child) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id p) childNatural
  have wraps : Natural (pair (pair p q) r) (pair (unit host) r) (ε_ D X ▷ Y) := by
    simpa only [tensorHom_id] using natural_tensor capNatural (natural_id r)
  rw [rootedBranch_read]
  exact natural_comp (natural_inverse (ρ_ X) (natural_rightUnitor p))
    (natural_comp feed (natural_comp (natural_inverse (α_ X D Y) (natural_associator p q r))
      (natural_comp wraps (natural_leftUnitor r))))

/-- Attaching a rooted branch is natural. -/
theorem attachRootedBranch_natural {host : Bool → C} {L R X D Y : C} [ExactPairing D X]
    (l : Passages host L) (r : Passages host R)
    (p : Passages host X) (q : Passages host D) (y : Passages host Y)
    {child : 𝟙_ C ⟶ D ⊗ Y}
    (childNatural : Natural (unit host) (pair q y) child)
    (capNatural : Natural (pair p q) (unit host) (ε_ D X)) :
    Natural (pair l (pair p r)) (pair l (pair y r)) (attachRootedBranch (L := L) (R := R) child) := by
  have branch : Natural (pair p r) (pair y r) (rootedBranch child ▷ R) := by
    simpa only [tensorHom_id] using natural_tensor
      (rootedBranch_natural p q y childNatural capNatural) (natural_id r)
  simpa only [attachRootedBranch,id_tensorHom] using natural_tensor (natural_id l) branch

end SymPlGH.NativeOwner
