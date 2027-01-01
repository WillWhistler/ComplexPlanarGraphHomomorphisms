module

public import SymPlGH.Evaluation.Symmetric.SuperPointsCoproduct
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints
public import SymPlGH.Algebra.SuperStar.SwapSeparabilityEven

/-!
# The graded centre projection as a sum over the graded blocks

See Lemmas 17.19 and 17.16. An endomorphism supported on the even and odd points that kills the odd
points is the sum over the even points of the projections onto their images (`eq_sum_of_superPoints`). When the image
of an even point has the coordinates of the separability operator of a special `*`-superalgebra at the coordinate
vector of the point, read on the even coordinates, the sum is the sum over the graded blocks of the projections onto
the block points (`sum_adjoint_coordPt_sep`); with blocks of one dimension `D` these are the normalized block points
(`eq_superCentreSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Algebra.SuperStar
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q) {V f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ V)} {W : Fin m' → (f ⟶ V)}

/-- The adjoint of a combination of the points is the conjugate combination of their adjoints. -/
theorem adjoint_coordPt (x : Fin m → ℂ) : d.adjoint (coordPt U x) = ∑ i, star (x i) • d.adjoint (U i) := by
  rw [coordPt_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, starRingEnd_apply]

/-- **An endomorphism supported on the even and odd points and killing the odd points** is the sum over the even
points of the projections onto their images. -/
theorem eq_sum_of_superPoints {Z : V ⟶ V} (hsupp : superProj d U W ≫ Z = Z) (Y : Fin m → Fin m → ℂ)
    (hU : ∀ i, U i ≫ Z = coordPt U (Y i)) (hW : ∀ j, W j ≫ Z = 0) :
    Z = ∑ i, d.adjoint (U i) ≫ coordPt U (Y i) := by
  rw [← hsupp, superProj, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Category.assoc, hU, hW, Limits.comp_zero, Finset.sum_const_zero, add_zero]

/-- **The projections onto the images of the even points under the separability operator** (Lemma 17.19): when the
image of the even point `i` has the coordinates `κ (sep e_i)` on the even coordinates, the sum over the even points of
the projections onto the images is `κ` times the sum over the graded blocks of `k_l⁻¹` times the projection onto the
block point. -/
theorem sum_adjoint_coordPt_sep {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks)
    (e : Fin m ⊕ Fin m' ≃ Fin A.N) (κ : ℂ) :
    ∑ i, d.adjoint (U i) ≫ coordPt U (fun n => κ * (A.sep *ᵥ Pi.single (e (.inl i)) 1) (e (.inl n))) =
      κ • ∑ l, ((Zb.k l : ℂ))⁻¹ • (d.adjoint (coordPt U (fun n => Zb.z l (e (.inl n)))) ≫
        coordPt U (fun n => Zb.z l (e (.inl n)))) := by
  have hc : ∀ i, (fun n => κ * (A.sep *ᵥ Pi.single (e (.inl i)) 1) (e (.inl n))) =
      ∑ l, (κ * (((Zb.k l : ℂ))⁻¹ * star (Zb.z l (e (.inl i))))) • fun n => Zb.z l (e (.inl n)) := fun i => by
    rw [Zb.sep_mulVec hsp]
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : FinSuperStarAlgebra.inner (Zb.z l) (Pi.single (e (.inl i)) (1 : ℂ)) = star (Zb.z l (e (.inl i))) := by
      rw [FinSuperStarAlgebra.inner, dotProduct, Finset.sum_eq_single (e (.inl i))]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [h1]
    ring
  simp_rw [hc, map_sum, map_smul, Preadditive.comp_sum, Linear.comp_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoint_coordPt, Preadditive.sum_comp, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, smul_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- **The projection onto a normalized block point** is `D⁻¹` times the projection onto the block point. -/
theorem adjoint_centrePt_comp (z : Fin m → ℂ) (D : ℕ) :
    d.adjoint (centrePt U z D) ≫ centrePt U z D = ((D : ℂ))⁻¹ • (d.adjoint (coordPt U z) ≫ coordPt U z) := by
  rw [centrePt, map_smul, map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, starRingEnd_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]

/-- **The graded centre projection is the sum over the graded blocks of the projections onto the normalized block
points** (Lemmas 17.19 and 17.16): for an endomorphism supported on the even and odd points, killing the odd
points and carrying the even point `i` to the point with the coordinates `κ (sep e_i)`, at blocks of one dimension
`D`. -/
theorem eq_superCentreSum {Z : V ⟶ V} (hsupp : superProj d U W ≫ Z = Z) {A : FinSuperStarAlgebra}
    (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N) (κ : ℂ)
    (hU : ∀ i, U i ≫ Z = coordPt U (fun n => κ * (A.sep *ᵥ Pi.single (e (.inl i)) 1) (e (.inl n))))
    (hW : ∀ j, W j ≫ Z = 0) {D : ℕ} (hk : ∀ l, Zb.k l = D) :
    Z = κ • ∑ l, d.adjoint (centrePt U (fun n => Zb.z l (e (.inl n))) D) ≫
      centrePt U (fun n => Zb.z l (e (.inl n))) D := by
  rw [eq_sum_of_superPoints d hsupp _ hU hW, sum_adjoint_coordPt_sep d hsp Zb e κ]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adjoint_centrePt_comp, hk]

end SymPlGH.Evaluation.Symmetric
