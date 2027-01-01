module

public import SymPlGH.Literature.CompactOpeningCoend
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Irreducible sector coordinates for the coend

Finite decompositions in the sector category and Schur's lemma give the
direct-sum formula of Section 17. The index of all simple sectors may be
infinite. Only the individual object decompositions have finite size.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical DirectSum TensorProduct

universe uS vS uC vC uF uJ

variable {S : Type uS} [Category.{vS} S] [Preadditive S] [Linear ℂ S]
variable {J : Type uJ} (γ : J → S)

/-- Simple representatives and finite resolutions of the identities in the sector category. -/
structure SectorDecomposition where
  size : S → ℕ
  sector : ∀ A : S, Fin (size A) → J
  into : ∀ (A : S) (j : Fin (size A)), γ (sector A j) ⟶ A
  out : ∀ (A : S) (j : Fin (size A)), A ⟶ γ (sector A j)
  total : ∀ A, ∑ j, out A j ≫ into A j = 𝟙 A
  hom_scalar : ∀ i (f : γ i ⟶ γ i), ∃ c : ℂ, f = c • 𝟙 (γ i)
  hom_zero : ∀ i j, i ≠ j → ∀ f : γ i ⟶ γ j, f = 0

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{uF} ℂ} [F.Additive] [F.Linear ℂ]
variable {X Y : C} {γ}

/-- The algebraic direct sum over the chosen simple sector representatives. -/
abbrev SectorTerms (I : S ⥤ C) (F : S ⥤ ModuleCat.{uF} ℂ) (γ : J → S) (X Y : C) :=
  ⨁ j : J, (I.obj (γ j) ⊗ X ⟶ Y) ⊗[ℂ] (F.obj (γ j))

/-- The term of the sector sum at `j` given by a coefficient and a fibre vector. -/
noncomputable def sectorTerm (j : J) (s : I.obj (γ j) ⊗ X ⟶ Y) (x : F.obj (γ j)) :
    SectorTerms I F γ X Y :=
  DirectSum.lof ℂ J _ j (s ⊗ₜ[ℂ] x)

private theorem sectorTerm_balance (D : SectorDecomposition γ) {i j : J}
    (a : γ i ⟶ γ j) (s : I.obj (γ j) ⊗ X ⟶ Y) (x : F.obj (γ i)) :
    sectorTerm i ((I.map a ▷ X) ≫ s) x = sectorTerm j s (F.map a x) := by
  by_cases h : i = j
  · subst j
    obtain ⟨c, rfl⟩ := D.hom_scalar i a
    simp [sectorTerm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · rw [D.hom_zero i j h a]
    simp [sectorTerm]

noncomputable def readFamily (D : SectorDecomposition γ) (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] SectorTerms I F γ X Y :=
  LinearMap.mk₂ ℂ
    (fun s x => ∑ j, sectorTerm (D.sector A j) ((I.map (D.into A j) ▷ X) ≫ s) (F.map (D.out A j) x))
    (by intros; simp [sectorTerm, Preadditive.comp_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (by intros; simp [sectorTerm, ← TensorProduct.smul_tmul', Finset.smul_sum])
    (by intros; simp [sectorTerm, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [sectorTerm, TensorProduct.tmul_smul, Finset.smul_sum])

@[simp]
theorem readFamily_apply (D : SectorDecomposition γ) (A : S)
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    readFamily D A s x =
      ∑ j, sectorTerm (D.sector A j) ((I.map (D.into A j) ▷ X) ≫ s) (F.map (D.out A j) x) := rfl

private theorem fibre_sum {A B : S} {α : Type*} (t : Finset α) (g : α → (A ⟶ B)) (x : F.obj A) :
    ∑ j ∈ t, F.map (g j) x = F.map (∑ j ∈ t, g j) x := by
  rw [F.map_sum]
  change ∑ j ∈ t, (F.map (g j)).hom x = (∑ j ∈ t, F.map (g j)).hom x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

omit [Preadditive S] [Linear ℂ S] [F.Additive] [F.Linear ℂ] in
private theorem fibre_id (A : S) (x : F.obj A) : F.map (𝟙 A) x = x := by
  rw [F.map_id]; rfl

theorem readFamily_balance (D : SectorDecomposition γ) {A B : S}
    (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    readFamily D A ((I.map a ▷ X) ≫ s) x = readFamily D B s (F.map a x) := by
  simp only [readFamily_apply]
  calc
    _ = ∑ j, ∑ k, sectorTerm (D.sector A j)
        ((I.map (D.into A j ≫ a ≫ D.out B k ≫ D.into B k) ▷ X) ≫ s) (F.map (D.out A j) x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h : ∑ k, D.into A j ≫ a ≫ D.out B k ≫ D.into B k = D.into A j ≫ a := by
        simp only [← Preadditive.comp_sum, D.total, Category.comp_id]
      have h' := congrArg (fun f => (I.map f ▷ X) ≫ s) h
      simp only [I.map_sum, sum_whiskerRight, Preadditive.sum_comp] at h'
      simp only [sectorTerm, ← map_sum, ← TensorProduct.sum_tmul, h']
      simp only [Functor.map_comp, comp_whiskerRight_assoc]
    _ = ∑ k, ∑ j, sectorTerm (D.sector A j)
        ((I.map (D.into A j ≫ a ≫ D.out B k ≫ D.into B k) ▷ X) ≫ s) (F.map (D.out A j) x) :=
      Finset.sum_comm
    _ = ∑ k, ∑ j, sectorTerm (D.sector B k)
        ((I.map (D.into B k) ▷ X) ≫ s) (F.map (D.out A j ≫ D.into A j ≫ a ≫ D.out B k) x) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      simpa only [Functor.map_comp, comp_whiskerRight, Category.assoc, ConcreteCategory.comp_apply] using
        sectorTerm_balance D (D.into A j ≫ a ≫ D.out B k)
          ((I.map (D.into B k) ▷ X) ≫ s) (F.map (D.out A j) x)
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h : ∑ j, D.out A j ≫ D.into A j ≫ a ≫ D.out B k = a ≫ D.out B k := by
        simp only [← Category.assoc, ← Preadditive.sum_comp, D.total, Category.id_comp]
      simp only [sectorTerm, ← map_sum, ← TensorProduct.tmul_sum]
      rw [show ∑ j, F.map (D.out A j ≫ D.into A j ≫ a ≫ D.out B k) x = F.map (a ≫ D.out B k) x by
        rw [fibre_sum, h]]
      simp only [Functor.map_comp, ConcreteCategory.comp_apply]

/-- Read the finite support of a coend arrow in simple-sector coordinates. -/
noncomputable def readSectors (D : SectorDecomposition γ) : Hom I F X Y →ₗ[ℂ] SectorTerms I F γ X Y :=
  lift (readFamily D) (readFamily_balance D)

/-- Reading the sectors of a pure arrow gives the sum over its sectors of the projected
    coefficients at the projected vectors. -/
@[simp]
theorem readSectors_of (D : SectorDecomposition γ) (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    readSectors D (of A s x) =
      ∑ j, sectorTerm (D.sector A j) ((I.map (D.into A j) ▷ X) ≫ s) (F.map (D.out A j) x) := by
  exact lift_of (readFamily D) (readFamily_balance D) A s x

/-- Insert the simple-sector summands into the coend. -/
noncomputable def writeSectors : SectorTerms I F γ X Y →ₗ[ℂ] Hom I F X Y :=
  DirectSum.toModule ℂ J _ fun j => TensorProduct.lift <|
    LinearMap.mk₂ ℂ (fun s x => of (γ j) s x) (of_add_left (γ j)) (of_smul_left (γ j))
      (of_add_right (γ j)) (of_smul_right (γ j))

/-- Writing a single sector term gives the pure arrow of its coefficient at its vector. -/
@[simp]
theorem writeSectors_sectorTerm (j : J) (s : I.obj (γ j) ⊗ X ⟶ Y) (x : F.obj (γ j)) :
    writeSectors (sectorTerm j s x) = of (γ j) s x := by
  simp [writeSectors, sectorTerm]

/-- Writing the sectors read from a morphism recovers it. -/
theorem writeSectors_readSectors (D : SectorDecomposition γ) (f : Hom I F X Y) :
    writeSectors (readSectors D f) = f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | pure A s x =>
    simp only [readSectors_of, map_sum, writeSectors_sectorTerm, of_balance]
    have h : ∑ j, F.map (D.into A j) (F.map (D.out A j) x) = x := by
      simp only [← ConcreteCategory.comp_apply, ← F.map_comp, fibre_sum, D.total,
        fibre_id]
    let v : F.obj A →ₗ[ℂ] Hom I F X Y :=
      { toFun := of A s, map_add' := of_add_right A s, map_smul' := fun c => of_smul_right A c s }
    change (∑ j, v (F.map (D.into A j) (F.map (D.out A j) x))) = v x
    rw [← map_sum, h]

/-- Reading the sector coordinates of a pure arrow at a simple sector gives its single sector term. -/
@[simp]
theorem readSectors_of_simple (D : SectorDecomposition γ) (i : J)
    (s : I.obj (γ i) ⊗ X ⟶ Y) (x : F.obj (γ i)) :
    readSectors D (of (γ i) s x) = sectorTerm i s x := by
  simp only [readSectors_of, sectorTerm_balance D]
  simp only [sectorTerm, ← map_sum, ← TensorProduct.tmul_sum, ← ConcreteCategory.comp_apply,
    ← F.map_comp, fibre_sum, D.total, fibre_id]

/-- Reading the sectors of a written family recovers it. -/
theorem readSectors_writeSectors (D : SectorDecomposition γ) (f : SectorTerms I F γ X Y) :
    readSectors D (writeSectors f) = f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | of A f =>
    change readSectors D (writeSectors (DirectSum.lof ℂ J _ A f)) = DirectSum.lof ℂ J _ A f
    induction f using TensorProduct.inductionOn with
    | tmul s x =>
      change readSectors D (writeSectors (sectorTerm A s x)) = sectorTerm A s x
      rw [writeSectors_sectorTerm, readSectors_of_simple]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- Expand a coend representative into the summands of its sector object. -/
theorem of_eq_sum_sectors (D : SectorDecomposition γ) (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    of A s x = ∑ j, of (γ (D.sector A j)) ((I.map (D.into A j) ▷ X) ≫ s) (F.map (D.out A j) x) := by
  simpa only [readSectors_of, map_sum, writeSectors_sectorTerm] using (writeSectors_readSectors D (of A s x)).symm

/-- The balanced coend has exactly the irreducible-sector coordinates of Müger's formula. -/
noncomputable def sectorEquiv (D : SectorDecomposition γ) : Hom I F X Y ≃ₗ[ℂ] SectorTerms I F γ X Y where
  __ := readSectors D
  invFun := writeSectors
  left_inv := writeSectors_readSectors D
  right_inv := readSectors_writeSectors D

end SymPlGH.CompactOpening
