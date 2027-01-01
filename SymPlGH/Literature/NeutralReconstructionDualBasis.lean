module

public import SymPlGH.Literature.CompactOpeningContraction
public import SymPlGH.Literature.NeutralReconstructionCoordinateStar

/-!
# The conjugated basis of the right dual

The fibre of the right dual has the basis transported by conjugation from a basis of the
original fibre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C]
variable {F : C ⥤ ModuleCat.{0} ℂ} {dC : ComplexDagger C}

variable [F.Monoidal]
variable (H : DualConjugation F dC) {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))

def NeutralReconstructionDualBasis.dualCoordinates (X : C) : (F.obj (Xᘁ) : Type) ≃ₗ[ℂ] Fin (d X) → ℂ :=
  (H.vectorEquiv X).symm.trans ((B X).equivFun.trans (starLinearEquiv ℂ (A := Fin (d X) → ℂ)))
open NeutralReconstructionDualBasis

/-- The coordinate basis on the fibre of the right dual, transported by
conjugation from the original fibre. -/
def dualBasis (X : C) : Module.Basis (Fin (d X)) ℂ (F.obj (Xᘁ)) := Module.Basis.ofEquivFun (dualCoordinates H B X)

/-- The dual basis vector is the conjugate of the basis vector. -/
theorem dualBasis_apply (X : C) (i : Fin (d X)) : dualBasis H B X i = H.conjugate X (B X i) := by
  apply (dualCoordinates H B X).injective
  rw [dualBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  funext j
  change (Pi.single i 1 : Fin (d X) → ℂ) j =
    star ((B X).equivFun ((H.vectorEquiv X).symm (H.vectorEquiv X (B X i))) j)
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self_apply, Pi.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, show j ≠ i from fun eq => h eq.symm]

/-- The covector of a coordinate functional is a dual basis vector. -/
theorem covector_coord (X : C) (i : Fin (d X)) : H.covector X ((B X).coord i) = (dualBasis H B X).coord i := by
  ext v : 1
  obtain ⟨x, rfl⟩ := (H.bijective X).2 v
  simp only [H.covector_conjugate, Module.Basis.coord_apply, dualBasis, Module.Basis.ofEquivFun_repr_apply]
  change star ((B X).repr x i) =
    star ((B X).equivFun ((H.vectorEquiv X).symm (H.vectorEquiv X x)) i)
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply]

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
