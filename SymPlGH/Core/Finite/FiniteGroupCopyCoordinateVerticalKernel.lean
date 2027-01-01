module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateFiberSum

/-!
# Coordinate projection and its vertical kernel

For a support subgroup of `A × B`, the kernel of first-coordinate
projection is canonically the subgroup of hidden coordinates whose
zero-visible pair belongs to the support. This equivalence identifies
the two finite sums used by coordinate contraction.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- First-coordinate projection of a subgroup of a product. -/
def groupCopyFirstProjection
    (L : AddSubgroup (A × B)) : L →+ A where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The hidden-coordinate support subgroup corresponding to the
kernel of first-coordinate projection. -/
def groupCopyVerticalSupport
    (L : AddSubgroup (A × B)) : AddSubgroup B :=
  L.comap (groupCopyCoordinateInclusion (A := A) (B := B))

/-- The two presentations of a vertical support coordinate are
canonically additively equivalent. -/
def groupCopyVerticalKernelEquiv
    (L : AddSubgroup (A × B)) :
    (groupCopyFirstProjection L).ker ≃+
      groupCopyVerticalSupport L := by
  let f : (groupCopyFirstProjection L).ker →
      groupCopyVerticalSupport L := fun x => by
    refine ⟨x.val.val.2, ?_⟩
    change (0, x.val.val.2) ∈ L
    have hx : x.val.val.1 = 0 := x.property
    convert x.val.property using 1
    exact Prod.ext hx.symm rfl
  let g : groupCopyVerticalSupport L →
      (groupCopyFirstProjection L).ker := fun b => by
    refine ⟨⟨(0, b.val), ?_⟩, ?_⟩
    · exact b.property
    · rfl
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
  }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  · intro b
    apply Subtype.ext
    rfl
  · intro x y
    apply Subtype.ext
    rfl

end SymPlGH.Core
