module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedHom

/-!
# Coefficients for finite product group equations
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] (C : FixedAffineProductPresentation G)

private def insertFactor (i : Fin C.factorCount) : ZMod (C.order i) →+ G where
  toFun z := C.coordinates.symm (Pi.single i z)
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add,map_add]

private theorem sum_insertFactor (x : G) :
    (∑ i, C.insertFactor i (C.coordinates x i)) = x := by
  apply C.coordinates.injective
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply,insertFactor,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ apart
    exact Pi.single_eq_of_ne apart.symm _
  · simp

/-- An additive map into the common cyclic ring has coefficients on
the scaled coordinates. Their values are fixed with the
group and the homomorphism. -/
theorem exists_commonLinearCoefficients (f : G →+ ZMod C.commonModulus) :
    ∃ coeff : Fin C.factorCount → ℕ, (∀ i, coeff i < C.commonModulus) ∧
      ∀ x, f x = ∑ i, ((coeff i * C.encodedCoordinate x i : ℕ) : ZMod C.commonModulus) := by
  have : NeZero C.commonModulus := ⟨C.commonPositive.ne'⟩
  let image (i : Fin C.factorCount) := f (C.insertFactor i 1)
  choose cert sourceScale targetScale bound using fun i =>
    commonModulus_certificate_exists (C.order i) C.commonModulus C.commonModulus (C.sourceScale i) 1
      (C.orderPositive i) C.commonPositive C.commonPositive (C.sourceFactor i) (Nat.mul_one _).symm
      (f.comp (C.insertFactor i))
  let coeff (i : Fin C.factorCount) := (cert i).coefficient
  refine ⟨coeff,bound,fun x => ?_⟩
  conv_lhs => rw [← C.sum_insertFactor x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : NeZero (C.order i) := ⟨(C.orderPositive i).ne'⟩
  have divide : coeff i * C.sourceScale i = (image i).val := by
    simpa only [sourceScale i,targetScale i,mul_one,coeff,image,AddMonoidHom.comp_apply] using (cert i).compatible
  calc
    f (C.insertFactor i (C.coordinates x i)) =
        (C.coordinates x i).val • image i := by
      conv_lhs =>
        rw [← ZMod.natCast_zmod_val (C.coordinates x i),
          show ((C.coordinates x i).val : ZMod (C.order i)) =
            (C.coordinates x i).val • (1 : ZMod (C.order i)) by simp]
      rw [map_nsmul,map_nsmul]
    _ = (coeff i * C.encodedCoordinate x i : ℕ) := by
      rw [encodedCoordinate,← mul_assoc,divide,Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul,mul_comm]

end SymPlGH.Bridge.FixedAffineProductPresentation
