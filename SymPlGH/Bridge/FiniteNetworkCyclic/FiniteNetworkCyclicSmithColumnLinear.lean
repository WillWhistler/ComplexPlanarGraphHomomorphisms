module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnVectorEquiv
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Linear structure of cyclic Smith column shears

The inverse change of variables is linear over the fixed cyclic ring.
This is the algebraic input for transporting an affine coset offset
and each printed kernel generator through a column operation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

variable {modulus count : ℕ}

/-- Transporting back along a column operation is additive. -/
theorem columnBackwardVector_add
    (source target : Fin count) (scalar : ZMod modulus)
    (left right : Fin count → ZMod modulus) :
    columnBackwardVector source target scalar (left + right) =
      columnBackwardVector source target scalar left +
        columnBackwardVector source target scalar right := by
  funext index
  by_cases hsource : index = source
  · subst index
    by_cases htarget : target = source
    · subst target
      simp [columnBackwardVector, Pi.add_apply]
      ring
    · simp [columnBackwardVector, Pi.add_apply]
      ring
  · simp [columnBackwardVector, Pi.add_apply, hsource]

/-- Transporting back along a column operation is homogeneous. -/
theorem columnBackwardVector_smul
    (source target : Fin count) (scalar coefficient : ZMod modulus)
    (labels : Fin count → ZMod modulus) :
    columnBackwardVector source target scalar (coefficient • labels) =
      coefficient • columnBackwardVector source target scalar labels := by
  funext index
  by_cases hsource : index = source
  · subst index
    by_cases htarget : target = source
    · subst target
      simp [columnBackwardVector, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [columnBackwardVector, Pi.smul_apply,
        smul_eq_mul]
      ring
  · simp [columnBackwardVector, Pi.smul_apply, hsource]

/-- Forward shearing is the inverse-shear formula with the negated
coefficient. -/
theorem columnBackwardVector_neg_eq_forward
    (source target : Fin count) (scalar : ZMod modulus)
    (labels : Fin count → ZMod modulus) :
    columnBackwardVector source target (-scalar) labels =
      columnForwardVector source target scalar labels := by
  funext index
  by_cases hsource : index = source
  · subst index
    simp [columnBackwardVector, columnForwardVector]
  · simp [columnBackwardVector, columnForwardVector, hsource]

/-- Inverse column addition as a linear equivalence on modular vectors. -/
noncomputable def columnBackwardLinearEquiv
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) :
    (Fin count → ZMod modulus) ≃ₗ[ZMod modulus]
      (Fin count → ZMod modulus) where
  toFun := columnBackwardVector source target scalar
  invFun := columnForwardVector source target scalar
  left_inv := (columnForwardVectorEquiv source target scalar
    hdistinct).right_inv
  right_inv := (columnForwardVectorEquiv source target scalar
    hdistinct).left_inv
  map_add' := columnBackwardVector_add source target scalar
  map_smul' := fun coefficient labels =>
    columnBackwardVector_smul source target scalar coefficient labels

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
