module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist
public import SymPlGH.Evaluation.Odd.Fine.LambdaLoop
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The centre column of a vacuum carried along an isometry (Section 15)

Lemma 15.17 (the block dimension `d_B` of the vacuum and its centre column
`m (1 ⊗ Z) m^* = d_B⁻¹`), Lemma 15.17 (the twisted vacuum `A_0 ⊗_τ D_0` on the letters of the two
vacuum lifts, inside the twisted host of the two probes).

For an isometry `u : Y → X` with range projection `E = u^* u`:

* `centreColumn`: the centre column `m^* (1 ⊗ Z) m` of a product, a unit and a passage, `Z` the separability
  projection `sepMorW`; `centreColumn_smul`: its multiples;
* `conj_sepMorW`, `conj_centreColumn`: **the separability projection and the centre column of the product
  `(u ⊗ u) M u^*`, the unit `η u^*` and the passage `(u ⊗ u) S (u^* ⊗ u^*)` are those of `M`, `η`, `S` conjugated by
  `u`**, when `M` and `S` are cut by `E` on both sides;
* `twist_natural'`: the middle exchange is natural for maps between different letters;
* `conj_twistedProduct`: **the twisted product of two compressed algebras through a compressed twist** is the twisted
  product of the ambient algebras, cut by the range projections, carried along `u = a ⊗ b`, when the twist passes the
  two range projections;
* `PaddingPresentations.readsL₂_centreColumn`: the centre column is read as the centre column of the readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

universe u v

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B X Y X' Y' A₀ B₀ X₀ Y₀ X₀' Y₀' : C}

/-- **The middle exchange is natural for maps between different letters**: maps of the outer letters pass it, and
maps of the middle letters are absorbed into the exchanged map. -/
theorem twist_natural' (φ : X ⊗ Y ⟶ Y' ⊗ X') (φ₀ : X₀ ⊗ Y₀ ⟶ Y₀' ⊗ X₀') (f₁ : A₀ ⟶ A) (g₁ : X₀ ⟶ X)
    (f₂ : Y₀ ⟶ Y) (g₂ : B₀ ⟶ B) (f₂' : Y₀' ⟶ Y') (g₁' : X₀' ⟶ X')
    (h : (g₁ ⊗ₘ f₂) ≫ φ = φ₀ ≫ (f₂' ⊗ₘ g₁')) :
    ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ twist A B φ = twist A₀ B₀ φ₀ ≫ ((f₁ ⊗ₘ f₂') ⊗ₘ (g₁' ⊗ₘ g₂)) := by
  have inner : (g₁ ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ ((α_ X Y B).inv ≫ (φ ⊗ₘ 𝟙 B) ≫ (α_ Y' X' B).hom) =
      ((α_ X₀ Y₀ B₀).inv ≫ (φ₀ ⊗ₘ 𝟙 B₀) ≫ (α_ Y₀' X₀' B₀).hom) ≫ (f₂' ⊗ₘ (g₁' ⊗ₘ g₂)) := by
    rw [← Category.assoc, associator_inv_naturality, Category.assoc,
      ← Category.assoc ((g₁ ⊗ₘ f₂) ⊗ₘ g₂), tensorHom_comp_tensorHom, h, Category.comp_id,
      ← Category.id_comp g₂, ← tensorHom_comp_tensorHom, Category.id_comp]
    simp only [Category.assoc]
    rw [associator_naturality]
  unfold twist
  rw [← Category.assoc, associator_naturality, Category.assoc, ← Category.assoc (f₁ ⊗ₘ _),
    tensorHom_comp_tensorHom, inner, Category.comp_id]
  conv_lhs => rw [← Category.id_comp f₁, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [associator_inv_naturality]

end Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (dg : MonoidalDagger C)

/-- **The centre column** `m^* (1 ⊗ Z) m` of a product `m`, a unit `η` and a passage `c`, with `Z` the separability
projection of `m`, `η` and `c`. -/
abbrev centreColumn {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  dg.adjoint m ≫ (X ◁ sepMorW dg m η c) ≫ m

/-- The centre column of multiples of a product and a unit. -/
theorem centreColumn_smul {X : C} (a b : ℂ) (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    centreColumn dg (a • m) (b • η) c =
      ((starRingEnd ℂ) a * a * (b * (starRingEnd ℂ) a * a * a)) • centreColumn dg m η c := by
  unfold centreColumn
  rw [SymPlGH.Evaluation.Odd.Chains.sepMorW_smul_smul, LinearMap.map_smulₛₗ, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_conj {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    dg.adjoint (f ⊗ₘ g) = dg.adjoint f ⊗ₘ dg.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, dg.adjoint_comp, dg.adjoint_whiskerRight, dg.adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

section Conj

variable {X Y : C} (u : Y ⟶ X)

/-- For an isometry `u` whose range projection is absorbed by `M`, the separability morphism of the
    data transported along `u`, conjugated back by `u`, is the separability morphism of `M`, `η`,
    `S`. -/
theorem conj_sepMorW (hu : u ≫ dg.adjoint u = 𝟙 Y) (M : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (S : X ⊗ X ⟶ X ⊗ X)
    (hM1 : ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) ≫ M = M) (hM2 : M ≫ dg.adjoint u ≫ u = M)
    (hS1 : ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) ≫ S = S)
    (hS2 : S ≫ ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) = S) :
    dg.adjoint u ≫ sepMorW dg ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) (η ≫ dg.adjoint u)
      ((u ⊗ₘ u) ≫ S ≫ (dg.adjoint u ⊗ₘ dg.adjoint u)) ≫ u = sepMorW dg M η S := by
  have hEadj : dg.adjoint (dg.adjoint u ≫ u) = dg.adjoint u ≫ u := by
    rw [dg.adjoint_comp, dg.adjoint_adjoint]
  have hMa1 : dg.adjoint M ≫ ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) = dg.adjoint M := by
    have h := congrArg dg.adjoint hM1
    rwa [dg.adjoint_comp, adjoint_tensorHom_conj, hEadj] at h
  have hMa2 : (dg.adjoint u ≫ u) ≫ dg.adjoint M = dg.adjoint M := by
    have h := congrArg dg.adjoint hM2
    rwa [dg.adjoint_comp, hEadj] at h
  have hadjMY : dg.adjoint ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) =
      u ≫ dg.adjoint M ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) := by
    rw [dg.adjoint_comp, dg.adjoint_comp, dg.adjoint_adjoint, adjoint_tensorHom_conj, Category.assoc]
  -- the inner passage-product and the outer product
  have hin : ((u ⊗ₘ u) ≫ S ≫ (dg.adjoint u ⊗ₘ dg.adjoint u)) ≫ ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) =
      (u ⊗ₘ u) ≫ S ≫ M ≫ dg.adjoint u := by
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, reassoc_of% hS2]
  have hout : ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) ≫ u = (u ⊗ₘ u) ≫ M := by
    simp only [Category.assoc]
    rw [hM2]
  have hE1 : (dg.adjoint u ≫ u) ≫ (dg.adjoint u ≫ u) = dg.adjoint u ≫ u := by
    rw [Category.assoc, reassoc_of% hu]
  have hSE : (X ◁ (dg.adjoint u ≫ u)) ≫ S = S := by
    conv_lhs => rw [← hS1]
    rw [← Category.assoc, MonoidalCategory.whiskerLeft_comp_tensorHom, hE1, hS1]
  have hg : (η ≫ dg.adjoint M ≫ (dg.adjoint u ⊗ₘ dg.adjoint u)) ≫ (u ⊗ₘ u) = η ≫ dg.adjoint M := by
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hMa1]
  unfold sepMorW
  rw [hadjMY, hin]
  have hst : (η ≫ dg.adjoint u) ≫ u ≫ dg.adjoint M ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) =
      η ≫ dg.adjoint M ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) := by
    simp only [Category.assoc]
    rw [reassoc_of% hMa2]
  rw [hst]
  have hA : (Y ◁ ((u ⊗ₘ u) ≫ S ≫ M ≫ dg.adjoint u)) ≫ (u ⊗ₘ u) ≫ M =
      (u ▷ (Y ⊗ Y)) ≫ (X ◁ (u ⊗ₘ u)) ≫ (X ◁ (S ≫ M)) ≫ M := by
    calc (Y ◁ ((u ⊗ₘ u) ≫ S ≫ M ≫ dg.adjoint u)) ≫ (u ⊗ₘ u) ≫ M
        = (Y ◁ ((u ⊗ₘ u) ≫ S ≫ M ≫ dg.adjoint u)) ≫ (Y ◁ u) ≫ (u ▷ X) ≫ M := by
          have e : (u ⊗ₘ u) ≫ M = (Y ◁ u) ≫ (u ▷ X) ≫ M := by
            rw [MonoidalCategory.tensorHom_def', Category.assoc]
          rw [e]
      _ = (Y ◁ ((u ⊗ₘ u) ≫ S ≫ M)) ≫ (u ▷ X) ≫ M := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
          simp only [Category.assoc, hM2]
      _ = (u ▷ (Y ⊗ Y)) ≫ (X ◁ ((u ⊗ₘ u) ≫ S ≫ M)) ≫ M := by rw [whisker_exchange_assoc]
      _ = _ := by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hB : (α_ Y Y Y).hom ≫ (u ▷ (Y ⊗ Y)) ≫ (X ◁ (u ⊗ₘ u)) =
      ((u ⊗ₘ u) ▷ Y) ≫ ((X ⊗ X) ◁ u) ≫ (α_ X X X).hom := by
    rw [← MonoidalCategory.tensorHom_def_assoc, ← MonoidalCategory.tensorHom_def, associator_naturality]
  simp only [Category.assoc]
  rw [hM2, hA, reassoc_of% hB, ← comp_whiskerRight_assoc, hg, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  conv_rhs => rw [← hSE]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]


/-- **The centre column of a vacuum carried along an isometry** is the conjugate of the centre column: for
`E = u^* u` cutting `M` and `S` on both sides, the column of `(u ⊗ u) M u^*`, `η u^*`, `(u ⊗ u) S (u^* ⊗ u^*)`
conjugated by `u` is the column of `M`, `η`, `S`. -/
theorem conj_centreColumn (hu : u ≫ dg.adjoint u = 𝟙 Y) (M : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (S : X ⊗ X ⟶ X ⊗ X)
    (hM1 : ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) ≫ M = M) (hM2 : M ≫ dg.adjoint u ≫ u = M)
    (hS1 : ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) ≫ S = S)
    (hS2 : S ≫ ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) = S) :
    dg.adjoint u ≫ centreColumn dg ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) (η ≫ dg.adjoint u)
      ((u ⊗ₘ u) ≫ S ≫ (dg.adjoint u ⊗ₘ dg.adjoint u)) ≫ u = centreColumn dg M η S := by
  have hZ := conj_sepMorW dg u hu M η S hM1 hM2 hS1 hS2
  have hEadj : dg.adjoint (dg.adjoint u ≫ u) = dg.adjoint u ≫ u := by
    rw [dg.adjoint_comp, dg.adjoint_adjoint]
  have hE1 : (dg.adjoint u ≫ u) ≫ (dg.adjoint u ≫ u) = dg.adjoint u ≫ u := by
    rw [Category.assoc, reassoc_of% hu]
  have hMa1 : dg.adjoint M ≫ ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) = dg.adjoint M := by
    have h := congrArg dg.adjoint hM1
    rwa [dg.adjoint_comp, adjoint_tensorHom_conj, hEadj] at h
  have hMa2 : (dg.adjoint u ≫ u) ≫ dg.adjoint M = dg.adjoint M := by
    have h := congrArg dg.adjoint hM2
    rwa [dg.adjoint_comp, hEadj] at h
  have hMa3 : dg.adjoint M ≫ ((dg.adjoint u ≫ u) ▷ X) = dg.adjoint M := by
    conv_lhs => rw [← hMa1]
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hE1, hMa1]
  have hadjMY : dg.adjoint ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) =
      u ≫ dg.adjoint M ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) := by
    rw [dg.adjoint_comp, dg.adjoint_comp, dg.adjoint_adjoint, adjoint_tensorHom_conj, Category.assoc]
  have key : (dg.adjoint u ⊗ₘ dg.adjoint u) ≫
      (Y ◁ sepMorW dg ((u ⊗ₘ u) ≫ M ≫ dg.adjoint u) (η ≫ dg.adjoint u)
        ((u ⊗ₘ u) ≫ S ≫ (dg.adjoint u ⊗ₘ dg.adjoint u))) ≫ (u ⊗ₘ u) =
      ((dg.adjoint u ≫ u) ▷ X) ≫ (X ◁ sepMorW dg M η S) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc, hZ, MonoidalCategory.tensorHom_def]
  unfold centreColumn
  rw [hadjMY]
  simp only [Category.assoc]
  rw [reassoc_of% key, hM2, reassoc_of% hMa3, ← Category.assoc (dg.adjoint u) u]
  rw [← Category.assoc (dg.adjoint u ≫ u), hMa2]

/-- **The twisted product of two compressed algebras through a compressed twist** (Lemma 15.17): for isometries
`a`, `b` with range projections `E_a`, `E_b` passed by the twist `τ`, the product `twist((b ⊗ a) τ (a^* ⊗ b^*))`
followed by the compressed products is `(u ⊗ u) ((E ⊗ E) (twist τ) (m_A ⊗ m_B) E) u^*` for `u = a ⊗ b`,
`E = u^* u`. -/
theorem conj_twistedProduct {A B A' B' : C} (a : A' ⟶ A) (b : B' ⟶ B) (ha : a ≫ dg.adjoint a = 𝟙 A')
    (hb : b ≫ dg.adjoint b = 𝟙 B') (τ : B ⊗ A ⟶ A ⊗ B)
    (hτ : ((dg.adjoint b ≫ b) ⊗ₘ (dg.adjoint a ≫ a)) ≫ τ = τ ≫ ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b)))
    (mA : A ⊗ A ⟶ A) (mB : B ⊗ B ⟶ B) :
    twist A' B' ((b ⊗ₘ a) ≫ τ ≫ (dg.adjoint a ⊗ₘ dg.adjoint b)) ≫
        (((a ⊗ₘ a) ≫ mA ≫ dg.adjoint a) ⊗ₘ ((b ⊗ₘ b) ≫ mB ≫ dg.adjoint b)) =
      ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ (((dg.adjoint (a ⊗ₘ b) ≫ (a ⊗ₘ b)) ⊗ₘ (dg.adjoint (a ⊗ₘ b) ≫ (a ⊗ₘ b))) ≫
        (twist A B τ ≫ (mA ⊗ₘ mB)) ≫ (dg.adjoint (a ⊗ₘ b) ≫ (a ⊗ₘ b))) ≫ dg.adjoint (a ⊗ₘ b) := by
  have hE : dg.adjoint (a ⊗ₘ b) ≫ (a ⊗ₘ b) = (dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b) := by
    rw [adjoint_tensorHom_conj, tensorHom_comp_tensorHom]
  have haE : a ≫ dg.adjoint a ≫ a = a := by rw [reassoc_of% ha]
  have hbE : b ≫ dg.adjoint b ≫ b = b := by rw [reassoc_of% hb]
  have haE' : (dg.adjoint a ≫ a) ≫ dg.adjoint a = dg.adjoint a := by rw [Category.assoc, ha, Category.comp_id]
  have hbE' : (dg.adjoint b ≫ b) ≫ dg.adjoint b = dg.adjoint b := by rw [Category.assoc, hb, Category.comp_id]
  have hEa : (dg.adjoint a ≫ a) ≫ (dg.adjoint a ≫ a) = dg.adjoint a ≫ a := by rw [Category.assoc, haE]
  have hEb : (dg.adjoint b ≫ b) ≫ (dg.adjoint b ≫ b) = dg.adjoint b ≫ b := by rw [Category.assoc, hbE]
  have s1 := twist_natural' (A := A) (B := B) (A₀ := A') (B₀ := B') (τ ≫ ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b)))
    ((b ⊗ₘ a) ≫ τ ≫ (dg.adjoint a ⊗ₘ dg.adjoint b)) a b a b a b (by
      simp only [Category.assoc, tensorHom_comp_tensorHom])
  have s2 := twist_natural' (A := A) (B := B) (A₀ := A) (B₀ := B) (τ ≫ ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b)))
    (((dg.adjoint b ≫ b) ⊗ₘ (dg.adjoint a ≫ a)) ≫ τ) (𝟙 A) (dg.adjoint b ≫ b) (dg.adjoint a ≫ a) (𝟙 B) (𝟙 A)
    (𝟙 B) (by
      rw [← Category.assoc, hτ, Category.assoc, tensorHom_comp_tensorHom, hEa, hEb, ← hτ,
        MonoidalCategory.id_tensorHom_id, Category.comp_id])
  have s3 := twist_natural' (A := A) (B := B) (A₀ := A) (B₀ := B) τ
    (((dg.adjoint b ≫ b) ⊗ₘ (dg.adjoint a ≫ a)) ≫ τ) (𝟙 A) (dg.adjoint b ≫ b) (dg.adjoint a ≫ a) (𝟙 B) (𝟙 A)
    (𝟙 B) (by rw [MonoidalCategory.id_tensorHom_id, Category.comp_id])
  have hab : ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) =
      ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ ((𝟙 A ⊗ₘ (dg.adjoint b ≫ b)) ⊗ₘ ((dg.adjoint a ≫ a) ⊗ₘ 𝟙 B)) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id, haE, hbE]
  have hT : ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ twist A B (τ ≫ ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b))) =
      ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ twist A B τ := by
    rw [hab, Category.assoc, s2, Category.assoc, s3]
  rw [hE, adjoint_tensorHom_conj]
  calc _ = twist A' B' ((b ⊗ₘ a) ≫ τ ≫ (dg.adjoint a ⊗ₘ dg.adjoint b)) ≫ ((a ⊗ₘ a) ⊗ₘ (b ⊗ₘ b)) ≫
          (mA ⊗ₘ mB) ≫ (dg.adjoint a ⊗ₘ dg.adjoint b) := by
        simp only [tensorHom_comp_tensorHom]
    _ = ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ twist A B τ ≫ (mA ⊗ₘ mB) ≫ (dg.adjoint a ⊗ₘ dg.adjoint b) := by
        rw [← reassoc_of% s1, reassoc_of% hT]
    _ = _ := by
        have e1 : ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ (((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b)) ⊗ₘ
            ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b))) = ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) := by
          simp only [tensorHom_comp_tensorHom, haE, hbE]
        have e2 : ((dg.adjoint a ≫ a) ⊗ₘ (dg.adjoint b ≫ b)) ≫ (dg.adjoint a ⊗ₘ dg.adjoint b) =
            dg.adjoint a ⊗ₘ dg.adjoint b := by
          rw [tensorHom_comp_tensorHom, haE', hbE']
        simp only [Category.assoc]
        rw [e2, reassoc_of% e1]

/-- A passage conjugated by maps of its two letters, whiskered, is the passage between the tensors of the maps. -/
theorem whisker_passage_conj {A A' B B' : C} (a : A' ⟶ A) (b : B' ⟶ B) (τ : B ⊗ A ⟶ A ⊗ B) (a' : A ⟶ A')
    (b' : B ⟶ B') : (B' ◁ a) ≫ ((b ▷ A) ≫ τ ≫ (A ◁ b')) ≫ (a' ▷ B') = (b ⊗ₘ a) ≫ τ ≫ (a' ⊗ₘ b') := by
  rw [MonoidalCategory.tensorHom_def' b a, MonoidalCategory.tensorHom_def' a' b']
  simp only [Category.assoc]

/-- **The cable of the passages of two compressed letters through two letters** is the cable of the passages,
carried along the tensor of the compressions, when each range projection passes the passage through the second
letter. -/
theorem cable_conj {Xt Xf Yt Yf : C} (ut : Yt ⟶ Xt) (uf : Yf ⟶ Xf)
    (hut : ut ≫ dg.adjoint ut = 𝟙 Yt) (huf : uf ≫ dg.adjoint uf = 𝟙 Yf)
    (τtt : Xt ⊗ Xt ⟶ Xt ⊗ Xt) (τtf : Xt ⊗ Xf ⟶ Xf ⊗ Xt) (τft : Xf ⊗ Xt ⟶ Xt ⊗ Xf) (τff : Xf ⊗ Xf ⟶ Xf ⊗ Xf)
    (htf : ((dg.adjoint ut ≫ ut) ▷ Xf) ≫ τtf = τtf ≫ (Xf ◁ (dg.adjoint ut ≫ ut)))
    (hff : ((dg.adjoint uf ≫ uf) ▷ Xf) ≫ τff = τff ≫ (Xf ◁ (dg.adjoint uf ≫ uf))) :
    passTensorLeftCoord (passCableCoord ((ut ▷ Xt) ≫ τtt ≫ (Xt ◁ dg.adjoint ut))
        ((ut ▷ Xf) ≫ τtf ≫ (Xf ◁ dg.adjoint ut)))
      (passCableCoord ((uf ▷ Xt) ≫ τft ≫ (Xt ◁ dg.adjoint uf)) ((uf ▷ Xf) ≫ τff ≫ (Xf ◁ dg.adjoint uf))) =
    ((ut ⊗ₘ uf) ▷ (Xt ⊗ Xf)) ≫ passTensorLeftCoord (passCableCoord τtt τtf) (passCableCoord τft τff) ≫
      ((Xt ⊗ Xf) ◁ (dg.adjoint ut ⊗ₘ dg.adjoint uf)) := by
  have aut : (dg.adjoint ut ≫ ut) ≫ dg.adjoint ut = dg.adjoint ut := by rw [Category.assoc, hut, Category.comp_id]
  have auf : (dg.adjoint uf ≫ uf) ≫ dg.adjoint uf = dg.adjoint uf := by rw [Category.assoc, huf, Category.comp_id]
  rw [passCableCoord_conj ut (dg.adjoint ut) τtt τtf htf aut, passCableCoord_conj uf (dg.adjoint uf) τft τff hff auf,
    passTensorLeftCoord_conj]

/-- A map carried along an isometry `u` is unchanged by the range projection `E = u^* u` on both sides. -/
theorem conj_cut {X Y : C} (u : Y ⟶ X) (hu : u ≫ dg.adjoint u = 𝟙 Y) (S : X ⊗ X ⟶ X ⊗ X) :
    (u ⊗ₘ u) ≫ S ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) = (u ⊗ₘ u) ≫ (((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u)) ≫ S ≫
      ((dg.adjoint u ≫ u) ⊗ₘ (dg.adjoint u ≫ u))) ≫ (dg.adjoint u ⊗ₘ dg.adjoint u) := by
  have h1 : u ≫ dg.adjoint u ≫ u = u := by rw [reassoc_of% hu]
  have h2 : (dg.adjoint u ≫ u) ≫ dg.adjoint u = dg.adjoint u := by rw [Category.assoc, hu, Category.comp_id]
  simp only [Category.assoc, tensorHom_comp_tensorHom, h2]
  rw [tensorHom_comp_tensorHom_assoc, h1]

/-- A passage natural for an isometry `i` is the passage through the target compressed by `i`. -/
theorem passage_eq_of_natural {A B W : C} (i : A ⟶ B) (hi : i ≫ dg.adjoint i = 𝟙 A) (p : W ⊗ A ⟶ A ⊗ W)
    (q : W ⊗ B ⟶ B ⊗ W) (h : (W ◁ i) ≫ q = p ≫ (i ▷ W)) : p = (W ◁ i) ≫ q ≫ (dg.adjoint i ▷ W) := by
  rw [reassoc_of% h, ← MonoidalCategory.comp_whiskerRight, hi, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- A multiple between two maps. -/
theorem comp_smul_comp {X Y Z W : C} (f : X ⟶ Y) (c : ℂ) (g : Y ⟶ Z) (h : Z ⟶ W) :
    f ≫ (c • g) ≫ h = c • (f ≫ g ≫ h) := by
  rw [Linear.smul_comp, Linear.comp_smul]

end Conj

section Reads

variable {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The centre column is read as the centre column of the readings** of the product, the unit and the passage. -/
theorem readsL₂_centreColumn {X : C} (P : PaddingPresentations κ M H X) {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X}
    {c : X ⊗ X ⟶ X ⊗ X} {Φm : P.Xo ⊗ P.Xo ⟶ P.Xo} {Φη : 𝟙_ Coord ⟶ P.Xo} {Φc : P.Xo ⊗ P.Xo ⟶ P.Xo ⊗ P.Xo}
    (hm : ReadsL₂ (tensor P P) P m Φm) (hη : ReadsL₂ (unit (κ := κ) P.left_cancel P.right_cancel) P η Φη)
    (hc : ReadsL₂ (tensor P P) (tensor P P) c Φc) :
    ReadsL₂ P P (centreColumn d m η c) (centreColumn Coord.dagger Φm Φη Φc) := by
  have hs₁ := readsL₂_comp (Pr := unit (κ := κ) P.left_cancel P.right_cancel) (Pr' := P) (Pr'' := tensor P P) hη
    (readsL₂_adjoint hm)
  have hs₂ := readsL₂_comp (Pr := tensor P P) (Pr' := tensor P P) (Pr'' := P) hc hm
  have hZ := readsL₂_lambdaCore P hs₁ hs₂ (readsL₂_id P) hm
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp] at hZ
  have hZ' : ReadsL₂ P P (sepMorW d m η c) (sepMorW Coord.dagger Φm Φη Φc) := hZ
  exact readsL₂_comp (Pr := P) (Pr' := tensor P P) (Pr'' := P) (readsL₂_adjoint hm)
    (readsL₂_comp (Pr := tensor P P) (Pr' := tensor P P) (Pr'' := P) (readsL₂_whiskerLeft P hZ') hm)

/-- **A passage compressed on its passing side by an inclusion is read** as the compressed reading. -/
theorem readsL₂_compressPass {R X : C} {PR : PaddingPresentations κ M H R} {P : PaddingPresentations κ M H X}
    {i : R ⟶ X} {u : PR.Xo ⟶ P.Xo} {p : R ⊗ X ⟶ X ⊗ R} {Φ : PR.Xo ⊗ P.Xo ⟶ P.Xo ⊗ PR.Xo}
    (hi : ReadsL₂ PR P i u) (hp : ReadsL₂ (tensor PR P) (tensor P PR) p Φ) :
    ReadsL₂ (tensor PR PR) (tensor PR PR) ((R ◁ i) ≫ p ≫ (d.adjoint i ▷ R))
      ((PR.Xo ◁ u) ≫ Φ ≫ (Coord.dagger.adjoint u ▷ PR.Xo)) := by
  intro W
  have e₁ := readsL₂_whiskerLeft PR hi W
  have e₂ := hp W
  have e₃ := readsL₂_whiskerRight PR (readsL₂_adjoint hi) W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor PR PR).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    ((tensor PR PR).presL W).inv) (Category.assoc _ _ _)

/-- **A map equal to a compressed passage is read** as the compressed reading of the passage. -/
theorem readsL₂_of_eq_compress {R X : C} {PR : PaddingPresentations κ M H R} {P : PaddingPresentations κ M H X}
    {i : R ⟶ X} {u : PR.Xo ⟶ P.Xo} {p : R ⊗ X ⟶ X ⊗ R} {Φ : PR.Xo ⊗ P.Xo ⟶ P.Xo ⊗ PR.Xo}
    (hi : ReadsL₂ PR P i u) (hp : ReadsL₂ (tensor PR P) (tensor P PR) p Φ) {s : R ⊗ R ⟶ R ⊗ R}
    (hs : s = (R ◁ i) ≫ p ≫ (d.adjoint i ▷ R)) :
    ReadsL₂ (tensor PR PR) (tensor PR PR) s ((PR.Xo ◁ u) ≫ Φ ≫ (Coord.dagger.adjoint u ▷ PR.Xo)) := by
  subst hs
  exact readsL₂_compressPass hi hp

end Reads

end SymPlGH.Evaluation.Odd.Fine
