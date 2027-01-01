module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPinRows
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan

/-!
# Additive typed coordinates of a fixed finite-product presentation

The source-scale embedding of each cyclic factor into the common
Smith modulus is additive and injective. Applying it in edge-major
order gives an injective additive encoder of physical group
assignments. On palette labels this encoder agrees with the numeric
word printed by the fixed-product program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The source-scale injection of one cyclic factor into the common
Smith ring. Its annihilator law follows from the fixed factorization
of the common modulus. -/
def factorToCommon (factor : Fin C.factorCount) :
    ZMod (C.order factor) →+ ZMod C.commonModulus := by
  let f : ℤ →+ ZMod C.commonModulus := {
    toFun := fun z : ℤ =>
      (z : ZMod C.commonModulus) *
        (C.sourceScale factor : ZMod C.commonModulus)
    map_zero' := by simp
    map_add' := by intros; simp [add_mul]
  }
  refine ZMod.lift (C.order factor) ⟨f, ?_⟩
  dsimp [f]
  rw [Int.cast_natCast, ← Nat.cast_mul, ← C.sourceFactor factor,
    ZMod.natCast_self]

/-- The additive factor injection evaluates to the same scaled
canonical residue as the numeric state-row encoder. -/
theorem factorToCommon_apply (factor : Fin C.factorCount)
    (value : ZMod (C.order factor)) :
    C.factorToCommon factor value =
      (C.sourceScale factor * value.val : ZMod C.commonModulus) := by
  letI : NeZero (C.order factor) :=
    ⟨Nat.ne_of_gt (C.orderPositive factor)⟩
  have hunit : C.factorToCommon factor 1 =
      (C.sourceScale factor : ZMod C.commonModulus) := by
    have hone : (1 : ZMod (C.order factor)) =
        ((1 : ℤ) : ZMod (C.order factor)) := by norm_num
    rw [hone]
    rw [factorToCommon, ZMod.lift_coe]
    simp
  conv_lhs => rw [← ZMod.natCast_zmod_val value]
  rw [show (value.val : ZMod (C.order factor)) =
    value.val • (1 : ZMod (C.order factor)) by simp,
    map_nsmul, hunit]
  simp [nsmul_eq_mul, mul_comm]

/-- The source-scale factor map loses no cyclic information. -/
theorem factorToCommon_injective (factor : Fin C.factorCount) :
    Function.Injective (C.factorToCommon factor) := by
  intro first second heq
  letI : NeZero C.commonModulus :=
    ⟨Nat.ne_of_gt C.commonPositive⟩
  letI : NeZero (C.order factor) :=
    ⟨Nat.ne_of_gt (C.orderPositive factor)⟩
  rw [C.factorToCommon_apply, C.factorToCommon_apply] at heq
  have hval := congrArg ZMod.val heq
  have hfirst : C.sourceScale factor * first.val <
      C.commonModulus := by
    simpa only [C.sourceFactor factor, Nat.mul_comm] using
      ((Nat.mul_lt_mul_left (C.sourceScale_pos factor)).mpr
        (ZMod.val_lt first))
  have hsecond : C.sourceScale factor * second.val <
      C.commonModulus := by
    simpa only [C.sourceFactor factor, Nat.mul_comm] using
      ((Nat.mul_lt_mul_left (C.sourceScale_pos factor)).mpr
        (ZMod.val_lt second))
  have hvalNat :
      (((C.sourceScale factor * first.val : ℕ) :
        ZMod C.commonModulus)).val =
      (((C.sourceScale factor * second.val : ℕ) :
        ZMod C.commonModulus)).val := by
    simpa only [Nat.cast_mul] using hval
  have hscaled : C.sourceScale factor * first.val =
      C.sourceScale factor * second.val := by
    simpa only [ZMod.val_natCast_of_lt hfirst,
      ZMod.val_natCast_of_lt hsecond] using hvalNat
  exact ZMod.val_injective (C.order factor)
    (Nat.mul_left_cancel (C.sourceScale_pos factor) hscaled)

/-- Edge-major physical assignments are encoded additively into the
common cyclic ring. -/
def typedAssignmentHom (edgeCount : ℕ) :
    (Fin edgeCount → G) →+
      (Fin (edgeCount * C.factorCount) → ZMod C.commonModulus) where
  toFun assignment coordinate :=
    let pair := finProdFinEquiv.symm coordinate
    C.factorToCommon pair.2
      (C.coordinates (assignment pair.1) pair.2)
  map_zero' := by
    funext coordinate
    simp
  map_add' := by
    intro left right
    funext coordinate
    simp

/-- The typed assignment encoder is injective, including empty
factor lists and empty edge sets. -/
theorem typedAssignmentHom_injective (edgeCount : ℕ) :
    Function.Injective (C.typedAssignmentHom edgeCount) := by
  intro left right heq
  funext edge
  apply C.coordinates.injective
  funext factor
  have hcoordinate := congrFun heq (finProdFinEquiv (edge, factor))
  apply C.factorToCommon_injective factor
  change C.factorToCommon
      (finProdFinEquiv.symm (finProdFinEquiv (edge, factor))).2
        (C.coordinates
          (left (finProdFinEquiv.symm
            (finProdFinEquiv (edge, factor))).1)
          (finProdFinEquiv.symm
            (finProdFinEquiv (edge, factor))).2) =
    C.factorToCommon
      (finProdFinEquiv.symm (finProdFinEquiv (edge, factor))).2
        (C.coordinates
          (right (finProdFinEquiv.symm
            (finProdFinEquiv (edge, factor))).1)
          (finProdFinEquiv.symm
            (finProdFinEquiv (edge, factor))).2) at hcoordinate
  have hpair : finProdFinEquiv.symm
      (finProdFinEquiv (edge, factor)) = (edge, factor) :=
    Equiv.symm_apply_apply _ _
  rw [hpair] at hcoordinate
  exact hcoordinate

/-- The additive typed encoder agrees exactly with the canonical
numeric word produced for physical palette labels. -/
theorem typedAssignmentHom_eq_encodedWord
    {d edgeCount : ℕ} (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d) :
    C.typedAssignmentHom edgeCount
        (fun edge => basis (assignment edge)) =
      cosetTypedVector C.commonModulus
        (edgeCount * C.factorCount)
        (C.encodeLabelWord basis
          (List.ofFn fun edge => (assignment edge).val)) := by
  funext coordinate
  rw [C.encodeLabelWord_typed_flat basis assignment]
  simp [typedAssignmentHom, cosetTypedVector,
    C.factorToCommon_apply, encodedCoordinate]

end FixedAffineProductPresentation

end SymPlGH.Bridge
