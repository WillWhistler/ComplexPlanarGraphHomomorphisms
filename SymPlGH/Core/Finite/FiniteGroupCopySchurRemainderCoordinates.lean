module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticSchurShearSum
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticFiberSupport

/-!
# The actual orthogonal remainder of a Schur step

A paid cyclic or pair step prints the shifted surviving generators.  The
coefficient-word sum in the Schur factorization is exactly the quadratic
sum on their image subgroup.  This identifies the mathematical carrier
for the next elimination step, including when a block sum is zero.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- The shifted surviving coefficient map into the current quadratic
carrier. -/
def groupCopySchurRemainderHom
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) : B →+ L where
  toFun b := coordinates (shift b, b)
  map_zero' := by simp
  map_add' x y := by
    change coordinates (shift (x + y), x + y) =
      coordinates (shift x, x) + coordinates (shift y, y)
    rw [map_add]
    exact map_add coordinates (shift x, x) (shift y, y)

/-- The remainder map sends `b` to the coordinates of `(shift b, b)`. -/
@[simp] theorem groupCopySchurRemainderHom_apply
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) (b : B) :
    groupCopySchurRemainderHom coordinates shift b =
      coordinates (shift b, b) := rfl

/-- The remainder map is injective. -/
theorem groupCopySchurRemainderHom_injective
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) :
    Function.Injective (groupCopySchurRemainderHom coordinates shift) := by
  intro x y h
  exact congrArg Prod.snd (coordinates.injective h)

/-- The surviving word space is additively equivalent to the actual
Schur remainder subgroup, with its physical shifted embedding. -/
noncomputable def groupCopySchurRemainderAddEquiv
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) :
    B ≃+ (groupCopySchurRemainderHom coordinates shift).range :=
  AddMonoidHom.ofInjective
    (groupCopySchurRemainderHom_injective coordinates shift)

/-- The remainder equivalence sends `b` to the coordinate point `(shift b, b)`. -/
@[simp] theorem groupCopySchurRemainderAddEquiv_val
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) (b : B) :
    ((groupCopySchurRemainderAddEquiv coordinates shift b :
      (groupCopySchurRemainderHom coordinates shift).range) : L) =
      coordinates (shift b, b) := by
  exact AddMonoidHom.ofInjective_apply
    (groupCopySchurRemainderHom_injective coordinates shift)

/-- The pivot coordinate and the physical remainder subgroup form a
complete additive coordinate system on the current carrier. -/
noncomputable def groupCopySchurBlockRemainderAddEquiv
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A) :
    A × (groupCopySchurRemainderHom coordinates shift).range ≃+ L :=
  ((AddEquiv.refl A).prodCongr
    (groupCopySchurRemainderAddEquiv coordinates shift).symm).trans
    ((groupCopySchurShearAddEquiv shift).trans coordinates)

/-- The block remainder equivalence adds the block coordinates and the remainder. -/
@[simp] theorem groupCopySchurBlockRemainderAddEquiv_apply
    {X A B : Type*}
    [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
    {L : AddSubgroup X}
    (coordinates : A × B ≃+ L)
    (shift : B →+ A)
    (a : A)
    (r : (groupCopySchurRemainderHom coordinates shift).range) :
    groupCopySchurBlockRemainderAddEquiv coordinates shift (a, r) =
      coordinates (a, 0) + r.val := by
  let b := (groupCopySchurRemainderAddEquiv coordinates shift).symm r
  have hr : r.val = coordinates (shift b, b) := by
    have h := (groupCopySchurRemainderAddEquiv coordinates shift).apply_symm_apply r
    exact (congrArg Subtype.val h).symm.trans
      (groupCopySchurRemainderAddEquiv_val coordinates shift b)
  change coordinates (a + shift b, b) = coordinates (a, 0) + r.val
  have hpair : (a + shift b, b) = (a, 0) + (shift b, b) := by
    ext <;> simp
  rw [hpair, map_add, hr]

end SymPlGH.Core
