module

public import SymPlGH.Tensor.Symmetry.SuperFibreProof
public import SymPlGH.Tensor.Symmetry.SuperBraidedFibre
public import SymPlGH.Evaluation.Symmetric.StructuralPalette
public import SymPlGH.Literature.CompactOpeningEvenUnitaryRows
public import SymPlGH.Literature.CompactOpeningEvenPointedCanonicalCurl
public import SymPlGH.Literature.CompactOpeningEvenUnit

/-!
# The symmetry inputs of the structural palette

Theorem 13.32 and Lemma 17.16: the inputs of `SymmetryInput` are the
braided fibre of the even neutral part with bases, and exchanged cups for the minus simples of the
second opening.

The full even neutral category with the inherited dagger satisfies the hypotheses of the unitary
super fibre, and when its generator has cups exchanged by its symmetry all parities are trivial
(`exists_unitarySuperFibre`). The super fibre is then an ordinary braided fibre with unitary
coordinates (`UnitarySuperFibre.toFunctor`, `braidedOf`): its arrow matrices are the reading
(`physicalMapRead_toFunctor`), its tensorator matrix is `J` (`tensoratorMatrix_toFunctor`), and its
unit is normalized (`unitFibre_toFunctor`). These unitary coordinates descend the dagger to the
second opening, with positive rows and self-adjoint projection representatives
(`evenDaggerFibre`, `evenOpenedRowStateOfUnitaryCoordinates`,
`evenOpenedKaroubi_exists_sameProjection`). With the canonical right curl of the source, the
exchanged cups of the minus simples follow (`evenFibre_normalizedOddCurl_of_canonical`). Hence the
symmetry inputs exist (`nonempty_symmetryInput`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits Idempotents
open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open scoped Matrix Kronecker TensorProduct

universe u v

section Coordinates

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S]
  [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S]
  {dS : MonoidalDagger S} (ω : UnitarySuperFibre S dS)

/-- The standard basis of the coordinate vectors. -/
abbrev stdBasisFun (X : S) : Module.Basis (Fin (ω.n X)) ℂ (ω.toFunctor.obj X) :=
  Pi.basisFun ℂ (Fin (ω.n X))

/-- Reading a morphism in the standard bases gives its matrix. -/
theorem physicalMapRead_toFunctor {X Y : S} (f : X ⟶ Y) :
    physicalMapRead ω.toFunctor (stdBasisFun ω X) (stdBasisFun ω Y) f = ω.map f := by
  rw [physicalMapRead]
  change LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (Matrix.toLin' (ω.map f)) = _
  ext i j
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, Matrix.transpose_apply]
  rfl

/-- The tensorator matrix in the standard bases is the comparison matrix. -/
theorem tensoratorMatrix_toFunctor (X Y : S) :
    tensoratorMatrix ω.toFunctor (stdBasisFun ω) X Y = ω.J X Y := by
  ext k ⟨i, j⟩
  rw [tensoratorMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  erw [Pi.basisFun_repr, Pi.basisFun_apply, Pi.basisFun_apply]
  change (ω.J X Y *ᵥ kronEquiv _ _ (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1)) k = _
  have e : kronEquiv (Fin (ω.n X)) (Fin (ω.n Y)) (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1) =
      Pi.single (i, j) 1 := by
    funext ⟨a, b⟩
    rw [kronEquiv_apply]
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, Pi.single_apply]
  rw [e, Matrix.mulVec_single_one]
  rfl

/-- The counit comparison sends a vector of the unit fibre to its inner product with the image of
    1. -/
theorem unitFibre_toFunctor (v : ω.toFunctor.obj (𝟙_ S)) :
    (Functor.OplaxMonoidal.η ω.toFunctor) v =
      star ((stdBasisFun ω (𝟙_ S)).equivFun ((Functor.LaxMonoidal.ε ω.toFunctor) (1 : ℂ))) ⬝ᵥ
        (stdBasisFun ω (𝟙_ S)).equivFun v := by
  change (v : Fin (ω.n (𝟙_ S)) → ℂ) ω.unitIdx = star (fun _ => (1 : ℂ)) ⬝ᵥ v
  simp only [dotProduct]
  rw [Finset.sum_eq_single ω.unitIdx]
  · simp
  · intro b _ hb
    exact absurd (ω.eq_unitIdx b) hb
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end Coordinates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C] [HasFiniteBiproducts C] [RightRigidCategory C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)
  (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))

end SymPlGH.Tensor.Symmetry
