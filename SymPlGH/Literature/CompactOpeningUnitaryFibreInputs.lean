module

public import SymPlGH.Literature.CompactOpeningCompletion
public import SymPlGH.Literature.CompactOpeningMatrixRowState
public import SymPlGH.Literature.PhysicalRealizationScalarUnit
public import SymPlGH.Literature.NeutralReconstructionConjugationFromDagger

/-!
# Positive coend inputs from a unitary fibre

The unitary coordinates determine the coend adjoint and make the
evaluation of a conjugate vector its squared norm. A rescaled adjoint
pairing gives the dimension-normalized coefficient squares for the
faithful rows, including when the supplied right duals are scaled.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Matrix ComplexDagger
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open NeutralReconstruction NeutralReconstruction.CoordinateAlgebra
open scoped TensorProduct

universe uS vS uC vC uJ

section Rescale

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
  [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S]

@[instance_reducible]
private def rescalePairing {A B : S} (P : ExactPairing A B) (a : ℂ) (live : a ≠ 0) :
    ExactPairing A B where
  coevaluation' := a • P.coevaluation
  evaluation' := a⁻¹ • P.evaluation
  coevaluation_evaluation' := by
    let _ := P
    change B ◁ (a • η_ A B) ≫ (α_ B A B).inv ≫ (a⁻¹ • ε_ A B) ▷ B = _
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ live, one_smul]
    exact ExactPairing.coevaluation_evaluation A B
  evaluation_coevaluation' := by
    let _ := P
    change (a • η_ A B) ▷ A ≫ (α_ A B A).hom ≫ A ◁ (a⁻¹ • ε_ A B) = _
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ live, one_smul]
    exact ExactPairing.evaluation_coevaluation A B

private def scalarIso (A : S) (a : ℂ) (live : a ≠ 0) : A ≅ A where
  hom := a • 𝟙 A
  inv := a⁻¹ • 𝟙 A
  hom_inv_id := by simp [Linear.comp_smul, smul_smul, live]
  inv_hom_id := by simp [Linear.comp_smul, smul_smul, live]

end Rescale

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable (dS : MonoidalDagger S) (dC : MonoidalDagger C)
variable (I : S ⥤ C) [I.Monoidal]
variable (F : S ⥤ ModuleCat.{0} ℂ) [F.Monoidal]
variable {m : S → ℕ} (B : ∀ A, Module.Basis (Fin (m A)) ℂ (F.obj A))
variable (preserveFibre : ∀ {A B' : S} (f : A ⟶ B'),
    physicalMapRead F (B B') (B A) (dS.adjoint f) = (physicalMapRead F (B A) (B B') f)ᴴ)
variable (unitaryFibreTensor : ∀ A B', (tensoratorMatrix F B A B')ᴴ * tensoratorMatrix F B A B' = 1)
variable (unitaryFibreUnit : ∀ v : F.obj (𝟙_ S), (η F v : ℂ) =
    star ((B (𝟙_ S)).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ S)).equivFun v)
variable (preserveSource : ∀ {A B : S} (f : A ⟶ B), dC.adjoint (I.map f) = I.map (dS.adjoint f))
variable (unitarySourceUnit : dC.adjoint (ε I) = η I)
variable (unitarySourceTensor : ∀ A B : S, dC.adjoint (δ I A B) = μ I A B)

local notation "V" => dualConjugationOfUnitaryFibre B unitaryFibreTensor dS preserveFibre unitaryFibreUnit

/-- Unit and tensor comparisons of a unitary fibre supply the actual
double-dual and tensor laws of the coend dagger. -/
def daggerFibreOfUnitaryCoordinates : DaggerFibre dS dC I F where
  vectors := (V).toConjugateFibre
  preserves := preserveSource
  unitUnitary := unitarySourceUnit
  tensorUnitary := unitarySourceTensor
  doubleVector := (V).double
  tensorVector A B x y := (V).tensor B A y x

include preserveFibre unitaryFibreTensor unitaryFibreUnit in
/-- Evaluation on a vector and its conjugate is its coordinate squared norm. -/
theorem fibrePositive_of_unitaryCoordinates (A : S) (x : F.obj A) :
    ∃ r : ℝ, 0 ≤ r ∧ fibreCap (F := F) (ε_ A (Aᘁ)) ((V).conjugate A x) x = (r : ℂ) := by
  refine ⟨∑ i : Fin (m A), ‖(B A).coord i x‖ ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  rw [fibreCap_conjugate_eq_sum V B
    (cap_dualConjugationOfUnitaryFibre B unitaryFibreTensor dS preserveFibre unitaryFibreUnit)]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.conj_mul' ((B A).coord i x)

variable [F.Additive] [F.Linear ℂ] [F.Faithful]

include F B in
omit [Linear ℂ S] [MonoidalCategory S] [RightRigidCategory S] [F.Monoidal] [F.Additive] [F.Linear ℂ] in
/-- Faithful finite coordinates have positive dimension on an object
with nonzero identity. -/
theorem fibreDimension_pos_of_id_ne_zero (A : S) (live : 𝟙 A ≠ 0) : 0 < m A := by
  by_contra! zero
  have empty : m A = 0 := Nat.eq_zero_of_le_zero zero
  apply live
  apply F.map_injective
  apply ModuleCat.hom_ext
  apply (LinearMap.toMatrix (B A) (B A)).injective
  apply Matrix.ext
  intro i j
  exact Fin.elim0 (Fin.cast empty i)

private def fibreMapReadLinear (A B' : S) : (A ⟶ B') →ₗ[ℂ] Matrix (Fin (m B')) (Fin (m A)) ℂ :=
  (LinearMap.toMatrix (B A) (B B')).toLinearMap.comp
    (ModuleCat.homLinearEquiv (S := ℂ)).toLinearMap |>.comp (F.mapLinearMap ℂ)

private def sourceFibreRow (A : S) : dS.toComplexDagger.RowState A :=
  RowState.ofMatrixRead (fun A => Fin (m A)) (fibreMapReadLinear F B) A
    (fun B' _ _ h => F.map_injective
      (ModuleCat.hom_ext ((LinearMap.toMatrix (B A) (B B')).injective h)))
    (fun f g => physicalMapRead_comp F (B _) (B _) (B _) f g) preserveFibre

include F B preserveFibre in
omit [RightRigidCategory S] in
private theorem exists_positive_scalarSquare {A : S} (f : 𝟙_ S ⟶ A) (live : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f ≫ dS.adjoint f = (r : ℂ) • 𝟙 (𝟙_ S) := by
  have scalarUnit := scalarUnit_of_monoidal_realization F
  obtain ⟨z, hz⟩ := scalarUnit.2 (f ≫ dS.adjoint f)
  have unitLive : (𝟙 (𝟙_ S) : 𝟙_ S ⟶ 𝟙_ S) ≠ 0 := by
    intro h
    apply zero_ne_one (α := ℂ)
    apply scalarUnit.1
    change (0 : ℂ) • 𝟙 (𝟙_ S) = (1 : ℂ) • 𝟙 (𝟙_ S)
    rw [zero_smul, one_smul, h]
  have self : dS.adjoint (f ≫ dS.adjoint f) = f ≫ dS.adjoint f := by
    rw [dS.adjoint_comp, dS.adjoint_adjoint]
  have real : star z = z := scalarUnit.1 (by
    have h := congrArg (fun g : 𝟙_ S ⟶ 𝟙_ S => dS.adjoint g) hz
    rw [map_smulₛₗ, dS.adjoint_id, self, ← hz, starRingEnd_apply] at h
    exact h)
  have im : z.im = 0 := by
    have read := congrArg Complex.im real
    rw [Complex.star_def, Complex.conj_im] at read
    linarith
  let row := sourceFibreRow dS F B preserveFibre (𝟙_ S)
  have idPos : 0 < (row.functional (𝟙 (𝟙_ S))).re := by
    have h := row.square_re_pos (𝟙 (𝟙_ S)) unitLive
    simpa only [dS.adjoint_id, Category.id_comp] using h
  have positive := row.square_re_pos f live
  change 0 < (row.functional (f ≫ dS.adjoint f)).re at positive
  rw [← hz, map_smul, smul_eq_mul, Complex.mul_re, im, zero_mul, sub_zero] at positive
  refine ⟨z.re, pos_of_mul_pos_left positive idPos.le, ?_⟩
  rw [← hz]
  exact congrArg (fun a : ℂ => a • 𝟙 (𝟙_ S)) (Complex.ext rfl im)

variable [MonoidalPreadditive S] [MonoidalLinear ℂ S]

include F B preserveFibre unitaryFibreTensor unitaryFibreUnit in
omit [MonoidalPreadditive S] [MonoidalLinear ℂ S] in
private theorem exists_positive_evaluationSquare (A : S) (positive : 0 < m A) :
    ∃ r : ℝ, 0 < r ∧ dS.adjoint (ε_ A (Aᘁ)) ≫ ε_ A (Aᘁ) = (r : ℂ) • 𝟙 (𝟙_ S) := by
  let i : Fin (m A) := ⟨0, positive⟩
  have nonzero : (ε_ A (Aᘁ)) ≠ 0 := by
    intro zero
    have read := cap_dualConjugationOfUnitaryFibre B unitaryFibreTensor dS
      preserveFibre unitaryFibreUnit A i i
    rw [zero] at read
    simp [fibreCap] at read
  have adjointNonzero : dS.adjoint (ε_ A (Aᘁ)) ≠ 0 := by
    intro zero
    apply nonzero
    have read := congrArg (fun g : 𝟙_ S ⟶ (Aᘁ) ⊗ A => dS.adjoint g) zero
    simpa only [dS.adjoint_adjoint, map_zero] using read
  obtain ⟨r, hr, read⟩ :=
    exists_positive_scalarSquare dS F B preserveFibre (dS.adjoint (ε_ A (Aᘁ))) adjointNonzero
  rw [dS.adjoint_adjoint] at read
  exact ⟨r, hr, read⟩

omit [RightRigidCategory S] [F.Additive] [F.Faithful] [MonoidalPreadditive S] [MonoidalLinear ℂ S] in
private theorem fibreCap_smul_cap {A B : S} (a : ℂ) (cap : A ⊗ B ⟶ 𝟙_ S)
    (x : F.obj A) (y : F.obj B) :
    fibreCap (F := F) (a • cap) x y = a * fibreCap (F := F) cap x y := by
  have carried : transportedCap (I := F) (a • cap) = a • transportedCap (I := F) cap := by
    simp only [transportedCap, F.map_smul, Linear.comp_smul, Linear.smul_comp]
  change (transportedCap (I := F) (a • cap)) (x ⊗ₜ[ℂ] y) = _
  rw [carried]
  rfl

omit [Preadditive S] [Linear ℂ S] [RightRigidCategory S] [F.Additive] [F.Linear ℂ] [F.Faithful]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] in
private theorem fibreCap_smul_left {A B : S} (a : ℂ) (cap : A ⊗ B ⟶ 𝟙_ S)
    (x : F.obj A) (y : F.obj B) :
    fibreCap (F := F) cap (a • x) y = a * fibreCap (F := F) cap x y := by
  change (transportedCap (I := F) cap).hom ((a • x) ⊗ₜ[ℂ] y) = _
  rw [← TensorProduct.smul_tmul', map_smul]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [I.Additive] [I.Linear ℂ]
variable {J : Type uJ} {γ : J → S}

local notation "K" => daggerFibreOfUnitaryCoordinates dS dC I F B preserveFibre
  unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor

include B preserveFibre unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor in
/-- Normalize the exact adjointed duals while retaining the prescribed
coend adjoint. The scale is chosen so that the coefficient contraction
has the inverse dimension of the sector. -/
theorem exists_normalizedDualBasis_of_unitaryCoordinates (positive : ∀ k, 0 < m (γ k)) :
    ∃ (N : NormalizedDualBasis F γ) (e : ∀ k, N.dual k ≅ (γ k)ᘁ),
      (∀ k, dC.adjoint (transportedCup (I := I) (N.pairing k).coevaluation) =
        (I.map (e k).hom ▷ I.obj (γ k)) ≫ transportedCap (ε_ (γ k) ((γ k)ᘁ))) ∧
      (∀ k (p : Fin (N.dim k)), F.map (e k).hom (N.dualVector k p) =
        (K).vectors.conjugate (γ k) (N.basis k p)) ∧
      (∀ (X Y : C) k, Function.Injective
        (bentCoefficient (I := I) (X := X) (Y := Y) (N.pairing k).coevaluation)) := by
  choose r rPos rSquare using fun k =>
    exists_positive_evaluationSquare dS F B preserveFibre unitaryFibreTensor unitaryFibreUnit
      (γ k) (positive k)
  let a (k : J) : ℝ := Real.sqrt ((m (γ k) : ℝ) / r k)
  let c (k : J) : ℂ := (a k : ℂ)
  have aPos (k : J) : 0 < a k := Real.sqrt_pos.2
    (div_pos (Nat.cast_pos.mpr (positive k)) (rPos k))
  have cLive (k : J) : c k ≠ 0 := Complex.ofReal_ne_zero.mpr (aPos k).ne'
  have rLive (k : J) : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rPos k).ne'
  have dimension (k : J) : c k * (c k * (r k : ℂ)) = (m (γ k) : ℂ) := by
    have aSquare : a k ^ 2 = (m (γ k) : ℝ) / r k :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (rPos k).le)
    have value : a k * (a k * r k) = (m (γ k) : ℝ) := by
      rw [← mul_assoc, ← pow_two, aSquare, div_mul_cancel₀ _ (rPos k).ne']
    change (a k : ℂ) * ((a k : ℂ) * (r k : ℂ)) = (m (γ k) : ℂ)
    exact_mod_cast value
  let N : NormalizedDualBasis F γ :=
    { dim := fun k => m (γ k)
      basis := fun k => B (γ k)
      dual := fun k => (γ k)ᘁ
      pairing := fun k => rescalePairing (adjointExactPairing dS (γ k) ((γ k)ᘁ)) (c k) (cLive k)
      cap := fun k => (c k * (r k : ℂ))⁻¹ • ε_ (γ k) ((γ k)ᘁ)
      cap_cup := fun k => by
        change (c k • dS.adjoint (ε_ (γ k) ((γ k)ᘁ))) ≫
          ((c k * (r k : ℂ))⁻¹ • ε_ (γ k) ((γ k)ᘁ)) = 𝟙 (𝟙_ S)
        simp only [Linear.smul_comp, Linear.comp_smul, rSquare, smul_smul]
        have scale : (c k * (r k : ℂ))⁻¹ * (c k * (r k : ℂ)) = 1 :=
          inv_mul_cancel₀ (mul_ne_zero (cLive k) (rLive k))
        first | rw [scale, one_smul] | (rw [scale]; dsimp only; rw [one_smul])
      dualVector := fun k p => (c k)⁻¹ • (V).conjugate (γ k) (B (γ k) p)
      contract := fun k p q => by
        rw [fibreCap_smul_cap, fibreCap_smul_left,
          cap_dualConjugationOfUnitaryFibre B unitaryFibreTensor dS preserveFibre unitaryFibreUnit]
        by_cases same : p = q
        · rw [ite_eq_left same, ite_eq_left same.symm, mul_one, ← _root_.mul_inv_rev, dimension]
        · rw [ite_eq_right same, ite_eq_right (Ne.symm same), mul_zero, mul_zero] }
  let e (k : J) : N.dual k ≅ (γ k)ᘁ := scalarIso ((γ k)ᘁ) (c k) (cLive k)
  refine ⟨N, e, ?_, ?_, ?_⟩
  · intro k
    change dC.adjoint (transportedCup (I := I) (c k • dS.adjoint (ε_ (γ k) ((γ k)ᘁ)))) =
      (I.map (c k • 𝟙 ((γ k)ᘁ)) ▷ I.obj (γ k)) ≫ transportedCap (ε_ (γ k) ((γ k)ᘁ))
    have adjointCup :
        dC.adjoint (transportedCup (I := I) (dS.adjoint (ε_ (γ k) ((γ k)ᘁ)))) =
          transportedCap (ε_ (γ k) ((γ k)ᘁ)) := by
      simp only [transportedCup, transportedCap, dC.adjoint_comp, unitarySourceUnit, unitarySourceTensor,
        preserveSource, dS.adjoint_adjoint, Category.assoc]
    have transportedScale :
        transportedCup (I := I) (c k • dS.adjoint (ε_ (γ k) ((γ k)ᘁ))) =
          c k • transportedCup (I := I) (dS.adjoint (ε_ (γ k) ((γ k)ᘁ))) := by
      simp only [transportedCup, I.map_smul, Linear.smul_comp, Linear.comp_smul]
    have real : (starRingEnd ℂ) (c k) = c k := Complex.conj_ofReal (a k)
    rw [transportedScale, map_smulₛₗ, real, adjointCup]
    simp only [I.map_smul, I.map_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]
  · intro k p
    change F.map (c k • 𝟙 ((γ k)ᘁ)) ((c k)⁻¹ • (V).conjugate (γ k) (B (γ k) p)) = _
    rw [F.map_smul, F.map_id]
    change c k • ((c k)⁻¹ • (V).conjugate (γ k) (B (γ k) p)) = _
    rw [smul_smul, mul_inv_cancel₀ (cLive k), one_smul]
    rfl
  · intro X Y k
    let _ := N.pairing k
    let _ := transportedExactPairing (I := I) (N.dual k) (γ k)
    exact bentCoefficient_injective (N.pairing k).coevaluation rfl

include B preserveFibre unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor in
theorem exists_expectRowStateOfUnitaryCoordinates (D : SectorDecomposition γ)
    {j : J} (unitSector : γ j ≅ 𝟙_ S) (positive : ∀ k, 0 < m (γ k))
    {X : C} (row : dC.toComplexDagger.RowState X) :
    ∃ h : (K).daggerOpened.RowState (show Opened I F from X),
      h.functional = row.functional ∘ₗ expect D unitSector := by
  obtain ⟨N, e, cup, vector, bend⟩ :=
    exists_normalizedDualBasis_of_unitaryCoordinates dS dC I F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor positive
  exact ⟨expectRowState (K) N D unitSector e cup vector row (bend X), rfl⟩

variable (D : SectorDecomposition γ) {j : J} (unitSector : γ j ≅ 𝟙_ S)
variable (positive : ∀ k, 0 < m (γ k))

/-- Faithful positive ambient rows extend along the expectation of the
actual dagger coend. -/
def expectRowStateOfUnitaryCoordinates {X : C} (row : dC.toComplexDagger.RowState X) :
    (K).daggerOpened.RowState (show Opened I F from X) :=
  Classical.choose (exists_expectRowStateOfUnitaryCoordinates dS dC I F B preserveFibre
    unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
    D unitSector positive row)

/-- The functional of the expected row state is the functional of `row` composed with the
    expectation onto the unit sector. -/
@[simp]
theorem expectRowStateOfUnitaryCoordinates_functional {X : C} (row : dC.toComplexDagger.RowState X) :
    (expectRowStateOfUnitaryCoordinates dS dC I F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor D unitSector positive row).functional =
      row.functional ∘ₗ expect D unitSector :=
  Classical.choose_spec (exists_expectRowStateOfUnitaryCoordinates dS dC I F B preserveFibre
    unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
    D unitSector positive row)

end SymPlGH.CompactOpening
