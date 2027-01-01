module

public import SymPlGH.Literature.CompactOpeningSquareRead

/-!
# Finite basis expansions of arbitrary coend arrows

Read each simple-sector tensor in the chosen fibre basis. The coefficient
array has finite support even when the sector set is infinite. This
makes the diagonal square calculation available at every algebraic arrow.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical DirectSum TensorProduct

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {J : Type uJ} {γ : J → S} {i : J} {X Y : C}
variable (B : NormalizedDualBasis F γ)

/-- Finite arrays of ambient coefficients in the chosen fibre bases. -/
abbrev BasisCoordinates (I : S ⥤ C) (X Y : C) := ⨁ p : BasisPosition B, I.obj (γ p.1) ⊗ X ⟶ Y

noncomputable def basisPositionMap (p : BasisPosition B) : (I.obj (γ p.1) ⊗ X ⟶ Y) →ₗ[ℂ] Hom I F X Y where
  toFun s := of (γ p.1) s (B.basis p.1 p.2)
  map_add' s t := of_add_left (γ p.1) s t _
  map_smul' z s := of_smul_left (γ p.1) z s _

/-- Assemble the finite coefficient array into the coend arrow. -/
noncomputable def writeBasis : BasisCoordinates B I X Y →ₗ[ℂ] Hom I F X Y :=
  DirectSum.toModule ℂ (BasisPosition B) _ (basisPositionMap B)

/-- Writing a single basis coordinate `s` at position `p` gives the pure arrow of `s` at the basis
    vector of `p`. -/
@[simp]
theorem writeBasis_single (p : BasisPosition B) (s : I.obj (γ p.1) ⊗ X ⟶ Y) :
    writeBasis B (DirectSum.lof ℂ (BasisPosition B) _ p s) = of (γ p.1) s (B.basis p.1 p.2) := by
  rw [writeBasis, DirectSum.toModule_lof]
  rfl

/-- Writing basis coordinates gives the basis sum. -/
theorem writeBasis_eq_basisSum (c : BasisCoordinates B I X Y) : writeBasis B c = basisSum B c.support c := by
  have h : (∑ p ∈ c.support, DirectSum.lof ℂ (BasisPosition B) _ p (c p)) = c := DFinsupp.sum_single
  calc
    writeBasis B c = writeBasis B (∑ p ∈ c.support, DirectSum.lof ℂ (BasisPosition B) _ p (c p)) :=
      congrArg (writeBasis B) h.symm
    _ = basisSum B c.support c := by simp [basisSum]

/-- The write map is surjective. -/
theorem writeBasis_surjective (D : SectorDecomposition γ) :
    Function.Surjective (writeBasis (I := I) (X := X) (Y := Y) B) := by
  intro f
  rw [← writeSectors_readSectors D f]
  generalize readSectors D f = t
  induction t using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add t v ht hv =>
    obtain ⟨t', ht'⟩ := ht
    obtain ⟨v', hv'⟩ := hv
    exact ⟨t' + v', by simp [ht', hv']⟩
  | of k t =>
    change ∃ c, writeBasis B c = writeSectors (DirectSum.lof ℂ J _ k t)
    induction t using TensorProduct.inductionOn with
    | tmul s x =>
      let v : (F.obj (γ k) : Type) →ₗ[ℂ] Hom I F X Y :=
        { toFun := of (γ k) s, map_add' := of_add_right (γ k) s,
          map_smul' := fun z => of_smul_right (γ k) z s }
      refine ⟨∑ j : Fin (B.dim k), DirectSum.lof ℂ (BasisPosition B) _ ⟨k, j⟩ ((B.basis k).repr x j • s), ?_⟩
      change _ = writeSectors (sectorTerm k s x)
      simp only [map_sum, writeBasis_single, writeSectors_sectorTerm, of_smul_left]
      have h := congrArg v ((B.basis k).sum_repr x)
      rw [map_sum] at h
      simpa only [map_smul, v, LinearMap.coe_mk, AddHom.coe_mk] using h
    | add s t hs ht =>
      obtain ⟨s', hs'⟩ := hs
      obtain ⟨t', ht'⟩ := ht
      exact ⟨s' + t', by simp [hs', ht']⟩

/-- The scalar-coordinate read at one sector and one basis vector. -/
noncomputable def basisRead (D : SectorDecomposition γ) (p : BasisPosition B) :
    Hom I F X Y →ₗ[ℂ] (I.obj (γ p.1) ⊗ X ⟶ Y) :=
  (TensorProduct.rid ℂ _).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id ((B.basis p.1).coord p.2) ∘ₗ
    DirectSum.component ℂ J _ p.1 ∘ₗ readSectors D

private theorem basisRead_single (D : SectorDecomposition γ)
    (p q : BasisPosition B) (a : I.obj (γ q.1) ⊗ X ⟶ Y) :
    basisRead B D p (of (γ q.1) a (B.basis q.1 q.2)) =
      DirectSum.component ℂ (BasisPosition B) (fun j => I.obj (γ j.1) ⊗ X ⟶ Y) p
        (DirectSum.lof ℂ (BasisPosition B) _ q a) := by
  rcases p with ⟨k, p⟩
  rcases q with ⟨l, q⟩
  by_cases h : l = k
  · subst l
    by_cases hpq : q = p
    · subst q
      simp only [basisRead, LinearMap.comp_apply, readSectors_of_simple, sectorTerm, DirectSum.component.lof_self,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_true, one_smul]
    · have hne : (⟨k, q⟩ : BasisPosition B) ≠ ⟨k, p⟩ := fun h => hpq (Sigma.mk.inj_iff.mp h).2.eq
      simp only [basisRead, LinearMap.comp_apply, readSectors_of_simple, sectorTerm, DirectSum.component.lof_self,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_eq_right hpq, DirectSum.component.of, dite_eq_right hne, zero_smul]
  · have hne : (⟨l, q⟩ : BasisPosition B) ≠ ⟨k, p⟩ := fun h2 => h (congrArg Sigma.fst h2)
    simp only [basisRead, LinearMap.comp_apply, readSectors_of_simple, sectorTerm,
      DirectSum.component.of, dite_eq_right h, dite_eq_right hne, map_zero]

/-- Reading after writing recovers the coordinates. -/
theorem basisRead_writeBasis (D : SectorDecomposition γ) (p : BasisPosition B) (c : BasisCoordinates B I X Y) :
    basisRead B D p (writeBasis B c) = c p := by
  change _ = DirectSum.component ℂ (BasisPosition B) _ p c
  induction c using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of q a =>
    let c : BasisCoordinates B I X Y := DirectSum.lof ℂ (BasisPosition B) _ q a
    change basisRead B D p (writeBasis B c) = DirectSum.component ℂ (BasisPosition B) _ p c
    rw [show writeBasis B c = of (γ q.1) a (B.basis q.1 q.2) from writeBasis_single B q a]
    exact basisRead_single B D p q a

/-- The write map is injective. -/
theorem writeBasis_injective (D : SectorDecomposition γ) :
    Function.Injective (writeBasis (I := I) (X := X) (Y := Y) B) := by
  intro a b h
  apply DFinsupp.ext
  intro p
  rw [← basisRead_writeBasis B D p a, ← basisRead_writeBasis B D p b, h]

/-- The coend and finite basis coefficient arrays are linearly equivalent. -/
noncomputable def basisEquiv (D : SectorDecomposition γ) : BasisCoordinates B I X Y ≃ₗ[ℂ] Hom I F X Y :=
  LinearEquiv.ofBijective (writeBasis B) ⟨writeBasis_injective B D, writeBasis_surjective B D⟩

/-- Read the adjoint expression using the dual basis and the source adjoint
of the bent coefficient. -/
noncomputable def basisAdjoint (D : SectorDecomposition γ)
    (adjoint : ∀ Z : C, (X ⟶ Z) → (Z ⟶ X)) (f : Hom I F X Y) : Hom I F Y X :=
  let c := (basisEquiv B D).symm f
  dualBasisSum B c.support (fun p => adjoint _ (bentCoefficient (B.pairing p.1).coevaluation (c p)))

/-- The trivial coefficient of the square is the dimension-weighted
sum of source squares over the actual finite support. -/
theorem expect_basisAdjoint_eq_sum (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (adjoint : ∀ Z : C, (X ⟶ Z) → (Z ⟶ X)) (f : Hom I F X Y) :
    let c := (basisEquiv B D).symm f
    expect D hUnit (comp f (basisAdjoint B D adjoint f)) =
      ∑ p ∈ c.support, (B.dim p.1 : ℂ)⁻¹ •
        (let q := bentCoefficient (B.pairing p.1).coevaluation (c p); q ≫ adjoint _ q) := by
  let c := (basisEquiv B D).symm f
  have hr : basisSum B c.support c = f := by
    rw [← writeBasis_eq_basisSum]
    exact (basisEquiv B D).apply_symm_apply f
  have h := expect_basisSum_comp B D hUnit c.support c
    (fun p => adjoint _ (bentCoefficient (B.pairing p.1).coevaluation (c p)))
  rw [hr] at h
  exact h

/-- A faithful source state makes the square read strictly positive at
every nonzero arrow, for the stated adjoint expression. -/
theorem expect_basisAdjoint_pos (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (adjoint : ∀ Z : C, (X ⟶ Z) → (Z ⟶ X)) (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (nonneg : ∀ (Z : C) (a : X ⟶ Z), 0 ≤ (τ (a ≫ adjoint Z a)).re)
    (strict : ∀ (Z : C) (a : X ⟶ Z), a ≠ 0 → 0 < (τ (a ≫ adjoint Z a)).re)
    (bendInjective : ∀ k, Function.Injective (bentCoefficient (I := I) (X := X) (Y := Y) (B.pairing k).coevaluation))
    (f : Hom I F X Y) (hf : f ≠ 0) : 0 < (τ (expect D hUnit (comp f (basisAdjoint B D adjoint f)))).re := by
  let c := (basisEquiv B D).symm f
  have hr : basisSum B c.support c = f := by
    rw [← writeBasis_eq_basisSum]
    exact (basisEquiv B D).apply_symm_apply f
  change 0 < (τ (expect D hUnit (comp f (dualBasisSum B c.support (fun p =>
    adjoint _ (bentCoefficient (B.pairing p.1).coevaluation (c p))))))).re
  have hp := expect_basisSum_square_pos B D hUnit c.support c adjoint τ nonneg strict bendInjective
    (show basisSum B c.support c ≠ 0 from hr ▸ hf)
  rwa [hr] at hp

end SymPlGH.CompactOpening
