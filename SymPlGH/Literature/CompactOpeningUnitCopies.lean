module

public import SymPlGH.Literature.CompactOpeningMonoidal
public import SymPlGH.Literature.CompactOpeningPointed
public import SymPlGH.Literature.CompactOpeningSectorStates
public import SymPlGH.Literature.NeutralReconstructionConjugationCoordinates

/-!
# The neutral fibre gives copies of the unit in the compact opening

The basis states and their cap costates pair to the Kronecker delta.
Their reverse products sum to the original identity by balancing the
fibre cup through the coend and applying the transported snake.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

universe uS vS uC vC

section Transport

variable {C E : Type*} [Category C] [Category E] [MonoidalCategory C]
  [MonoidalCategory E] [Preadditive C] [Preadditive E]

/-- An isomorphic object has the same splitting into copies of the unit. -/
def UnitCopies.ofIso {X Y : C} {n : ℕ} (P : UnitCopies X n) (e : X ≅ Y) : UnitCopies Y n where
  into j := P.into j ≫ e.hom
  out j := e.inv ≫ P.out j
  diagonal j := by simp [P.diagonal]
  offDiagonal i j distinct := by simp [P.offDiagonal i j distinct]
  total := by
    have terms (j : Fin n) :
        (e.inv ≫ P.out j) ≫ (P.into j ≫ e.hom) = e.inv ≫ (P.out j ≫ P.into j) ≫ e.hom := by
      simp only [Category.assoc]
    simp only [terms]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, P.total, Category.id_comp, Iso.inv_hom_id]

/-- An additive functor carrying the tensor unit to the tensor unit
preserves the splitting. -/
def UnitCopies.map {X : C} {n : ℕ} (P : UnitCopies X n) (K : C ⥤ E) [K.Additive]
    (unitIso : 𝟙_ E ≅ K.obj (𝟙_ C)) : UnitCopies (K.obj X) n where
  into j := unitIso.hom ≫ K.map (P.into j)
  out j := K.map (P.out j) ≫ unitIso.inv
  diagonal j := by
    rw [Category.assoc, ← K.map_comp_assoc, P.diagonal, K.map_id, Category.id_comp, Iso.hom_inv_id]
  offDiagonal i j distinct := by
    rw [Category.assoc, ← K.map_comp_assoc, P.offDiagonal i j distinct, K.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  total := by
    calc
      _ = ∑ j, K.map (P.out j ≫ P.into j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp
      _ = _ := by rw [← K.map_sum, P.total, K.map_id]

end Transport

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal]

section Cup

variable {A D : S} [ExactPairing A D]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem sectorCup_coefficient :
    (I.map (η_ A D) ▷ I.obj A) ≫
        compositionCoefficient (transportedCap (I := I) (ε_ A D)) (ρ_ (I.obj A)).hom =
      sourceCoefficient (I := I) (𝟙 (I.obj A)) := by
  let p := transportedExactPairing (I := I) A D
  have snake := congrArg (fun f : (𝟙_ C) ⊗ I.obj A ⟶ I.obj A ⊗ (𝟙_ C) => f ≫ (ρ_ (I.obj A)).hom)
    (@ExactPairing.evaluation_coevaluation C _ _ (I.obj A) (I.obj D) p)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at snake
  have cup : I.map (η_ A D) ≫ δ I A D = η I ≫ transportedCup (I := I) (η_ A D) := by
    simp only [transportedCup, Functor.Monoidal.η_ε_assoc]
  simp only [compositionCoefficient, sourceCoefficient, Category.comp_id, ← comp_whiskerRight_assoc]
  rw [cup, comp_whiskerRight, Category.assoc]
  exact congrArg (fun f : (𝟙_ C) ⊗ I.obj A ⟶ I.obj A => (η I ▷ I.obj A) ≫ f) snake

/-- With the transported cup expansion, the reverse cap-state products
give the identity on the original sector object inside the coend. -/
theorem sum_sectorCostate_comp_state {n : ℕ} (b : Fin n → F.obj A) (u : Fin n → F.obj D)
    (cupRead : transportedCup (I := F) (η_ A D) (1 : ℂ) = ∑ j, b j ⊗ₜ[ℂ] u j) :
    ∑ j, comp (sectorCostate (I := I) (ε_ A D) (u j)) (sectorState A (b j)) =
      source (𝟙 (I.obj A)) := by
  let t := compositionCoefficient (transportedCap (I := I) (ε_ A D)) (ρ_ (I.obj A)).hom
  let assemble : (F.obj (A ⊗ D) : Type) →ₗ[ℂ] Hom I F (I.obj A) (I.obj A) :=
    { toFun := of (A ⊗ D) t
      map_add' := of_add_right (A ⊗ D) t
      map_smul' := fun z => of_smul_right (A ⊗ D) z t }
  have read := congrArg (μ F A D).hom cupRead
  change μ F A D (δ F A D (F.map (η_ A D) (ε F (1 : ℂ)))) = _ at read
  have inverse : δ F A D ≫ μ F A D = 𝟙 _ := Functor.Monoidal.δ_μ F A D
  rw [← ConcreteCategory.comp_apply, inverse, ConcreteCategory.id_apply, map_sum] at read
  calc
    _ = ∑ j, assemble (μ F A D (b j ⊗ₜ[ℂ] u j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sectorCostate, sectorState, comp_of, compPure]
      rfl
    _ = assemble (F.map (η_ A D) (ε F (1 : ℂ))) := by rw [read, map_sum]
    _ = _ := by
      change of (A ⊗ D) t (F.map (η_ A D) (ε F (1 : ℂ))) = _
      rw [← of_balance, show (I.map (η_ A D) ▷ I.obj A) ≫ t = sourceCoefficient (𝟙 (I.obj A))
        from sectorCup_coefficient]
      rfl

end Cup

section UnitCopies

variable [BraidedCategory S]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.Braided]

local notation "IC" => centralImage J
/-- The monoidal structure on `Opened IC F`. -/
local instance unitCopiesOpeningMonoidal : MonoidalCategory (Opened IC F) := monoidalOpened J F

variable {A D : S} [ExactPairing A D]

/-- Paired fibre coordinates and the actual cup give unit copies in the
monoidal compact opening. -/
def unitCopiesOfPairedFibre {n : ℕ} (b : Fin n → F.obj A) (u : Fin n → F.obj D)
    (capRead : ∀ i j, fibreCap (F := F) (ε_ A D) (u j) (b i) = if i = j then 1 else 0)
    (cupRead : transportedCup (I := F) (η_ A D) (1 : ℂ) = ∑ j, b j ⊗ₜ[ℂ] u j) :
    UnitCopies ((inclusion IC F).obj ((IC).obj A)) n where
  into j := sectorState (I := IC) A (b j)
  out j := sectorCostate (I := IC) (ε_ A D) (u j)
  diagonal j := by
    change comp (sectorState (I := IC) A (b j)) (sectorCostate (ε_ A D) (u j)) = source (𝟙 (𝟙_ C))
    simp only [sectorState_comp_costate, capRead, ↓reduceIte, one_smul]
  offDiagonal i j distinct := by
    change comp (sectorState (I := IC) A (b i)) (sectorCostate (ε_ A D) (u j)) = 0
    simp only [sectorState_comp_costate, capRead, distinct, ↓reduceIte, zero_smul]
    exact (inclusion IC F).map_zero (𝟙_ C) (𝟙_ C)
  total := by
    change (∑ j, comp (sectorCostate (I := IC) (ε_ A D) (u j)) (sectorState A (b j))) =
      source (𝟙 ((IC).obj A))
    exact sum_sectorCostate_comp_state (I := IC) b u cupRead

end UnitCopies

section FiniteFibre

open NeutralReconstruction.CoordinateAlgebra

variable [BraidedCategory S] [RightRigidCategory S]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.Braided]
variable {d : S → ℕ} (B : ∀ A, Module.Basis (Fin (d A)) ℂ (F.obj A))

local notation "IC" => centralImage J
/-- The monoidal structure on `Opened IC F`. -/
local instance neutralCollapseOpeningMonoidal : MonoidalCategory (Opened IC F) := monoidalOpened J F

def pairedFibreCoordinates (A : S) : (F.obj (Aᘁ) : Type) ≃ₗ[ℂ] Fin (d A) → ℂ :=
  (conjugationFromCoordinates B A).symm.trans
    ((B A).equivFun.trans (starLinearEquiv ℂ (A := Fin (d A) → ℂ)))

def pairedFibreBasis (A : S) : Module.Basis (Fin (d A)) ℂ (F.obj (Aᘁ)) :=
  Module.Basis.ofEquivFun (pairedFibreCoordinates F B A)

theorem pairedFibreBasis_apply (A : S) (i : Fin (d A)) :
    pairedFibreBasis F B A i = conjugationFromCoordinates B A (B A i) := by
  apply (pairedFibreCoordinates F B A).injective
  rw [pairedFibreBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  funext j
  change (Pi.single i 1 : Fin (d A) → ℂ) j =
    star ((B A).equivFun ((conjugationFromCoordinates B A).symm (conjugationFromCoordinates B A (B A i))) j)
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self_apply, Pi.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, show j ≠ i from fun eq => h eq.symm]

/-- Every actual even sector object splits into copies of the unit in
the compact opening, indexed by the dimension of its fibre. -/
def unitCopiesOfFibreBasis (A : S) : UnitCopies ((inclusion IC F).obj ((IC).obj A)) (d A) := by
  let u := pairedFibreBasis F B A
  have capRead (i j : Fin (d A)) : fibreCap (F := F) (ε_ A (Aᘁ)) (u j) (B A i) = if i = j then 1 else 0 := by
    rw [show u j = conjugationFromCoordinates B A (B A j) from pairedFibreBasis_apply F B A j,
      cap_conjugationFromCoordinates]
    by_cases h : i = j
    · simp [h]
    · simp [h, show j ≠ i from fun eq => h eq.symm]
  let : ExactPairing (F.obj A) (F.obj (Aᘁ)) := transportedExactPairing (I := F) A (Aᘁ)
  have eval (i j : Fin (d A)) : (ε_ (F.obj A) (F.obj (Aᘁ)) (u i ⊗ₜ[ℂ] B A j) : ℂ) = if i = j then 1 else 0 := by
    change fibreCap (F := F) (ε_ A (Aᘁ)) (u i) (B A j) = _
    rw [capRead]
    by_cases h : i = j
    · simp [h]
    · simp [h, show j ≠ i from fun eq => h eq.symm]
  have cupRead := cup_eq_sum_of_evaluation (B A) u eval
  exact unitCopiesOfPairedFibre J F (B A) u capRead cupRead

end FiniteFibre

end SymPlGH.CompactOpening
