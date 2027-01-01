module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineLaws

/-!
# The neutral isomorphism of a field line at a reading

See Lemmas 17.9, 17.19 and 17.8.

The weights of a line are maps of right modules (`evenField_rightModule`, `oddField_rightModule`, in host
coordinates). A field line is invertible at every reading: by the zig-zag and the two closings of the line
(`line_zigzag_read`, `line_cap_swap_read`), every map from the line into a strand beside the line is a point of the
strand beside the line (`linePoint_spec`, pure monoidal). So the exchange of a point of the strand past the line is
its neutral image beside the line (`lineAlpha`, `lineAlpha_spec`). With the module laws of the
weights and of the line exchange at the reading
(`evenField_lineSwap_read`, `oddField_lineSwap_read`, `exch_leftAct_read`, `exch_rightAct_read`), the generic laws
`lineMul_lmul`, `lineMul_rmul` and `lineMul_rmod` give, at every reading:

* the even weight carries the left multiplication by a point to that by its neutral image and the right
  multiplication to itself (`evenField_lmulA_read`, `evenField_rmulA_read`);
* the odd weight carries them to the left action of the neutral image and the right action through the split
  (`oddField_lmulA_read`, `oddField_splitActX_read`);
* the line exchange of an odd strand carries its left and its right action to those of the neutral image
  (`exch_leftActX_read`, `exch_splitActX_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- The tensor of vectors is homogeneous in its left factor. -/
theorem vkron_smul_left {α β : Type} (c : ℂ) (u : α → ℂ) (w : β → ℂ) : vkron (c • u) w = c • vkron u w := by
  ext p
  simp [vkron, mul_assoc]

/-- **The weight of a line is a map of right modules**, in host coordinates. -/
theorem field_module_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) :
    fieldHost w t * Matrix.kroneckerMap (· * ·) (t * tᴴ) ((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.kroneckerMap (· * ·) (fieldHost w t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, z⟩ := q
  rw [single_vkron, single_vkron]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_adj_mulVec_vkron, Matrix.one_mulVec,
    fieldHost_mulVec, copyAdj_vkron, vkron_smul_left, Matrix.mulVec_smul]
  ext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The even weight of a line is a map of right modules** (Lemma 17.8: `T(a z e) = alpha(a) T(z) e`). -/
theorem evenField_rightModule (P : PaletteData L) (words : W → List (LineLetter L.period)) (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    (statePalette P words).read' (.comp (.tensor (.id _) (.gen (mulAGen P words))) (evenFieldDiagS P words r hk)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (evenFieldDiagS P words r hk) (.id _)) (.gen (mulAGen P words)))) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_evenFieldDiagS, mulAGen_val, stateRange_line,
    stateRange_even, stateRange_tensor]
  exact field_module_host _ _

/-- **The odd weight of a line is a map of right modules**, in host coordinates. -/
theorem oddField_module_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hJ : Jᴴ * J = 1) (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) :
    J * fieldHost w t * Matrix.kroneckerMap (· * ·) (t * tᴴ) ((1 : Matrix (Fin n) (Fin n) ℂ) *
        (classCopy (n := n))ᴴ * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
          (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (Matrix.kroneckerMap (· * ·) J (1 : Matrix (Fin n) (Fin n) ℂ) * classCopy (n := n) * Jᴴ)ᴴ *
          Matrix.kroneckerMap (· * ·) (J * fieldHost w t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hJJ : ∀ v : Fin n → ℂ, Jᴴ *ᵥ (J *ᵥ v) = v := iso_mulVec J hJ
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, z⟩ := q
  rw [single_vkron, single_vkron]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_adj_mulVec_vkron, Matrix.one_mulVec,
    fieldHost_mulVec, copyAdj_vkron, vkron_smul_left, Matrix.mulVec_smul, hJJ]
  simp only [mul_assoc]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The odd weight of a line is a map of right modules** into the right action through the split. -/
theorem oddField_rightModule (P : PaletteData L) (words : W → List (LineLetter L.period)) (r : Fin L.period)
    (o : Bool) (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    (statePalette P words).read' (.comp (.tensor (.id _) (.gen (mulAGen P words))) (oddFieldDiagS P words r o hk)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (oddFieldDiagS P words r o hk) (.id _)) (.adjoint (splitDiagS P words o)))) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_oddFieldDiagS, stateExp_splitDiagS, mulAGen_val,
    stateRange_line, stateRange_even, stateRange_tensor]
  exact oddField_module_host _ (oddChartOf_iso P o) _ _

section Invertible

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Lo Lb A : C} (c₁ : 𝟙_ C ⟶ Lo ⊗ Lb)
  (k₁ : Lo ⊗ Lb ⟶ 𝟙_ C) (k₂ : Lb ⊗ Lo ⟶ 𝟙_ C)

/-- **The point of a map into a line beside a strand**: the cup of the line, the map, and the cap. -/
def linePoint (φ : Lo ⟶ A ⊗ Lo) : 𝟙_ C ⟶ A :=
  c₁ ≫ (φ ▷ Lb) ≫ (α_ A Lo Lb).hom ≫ (A ◁ k₁) ≫ (ρ_ A).hom

/-- **Every map from a line into a strand beside the line is a point of the strand beside the line** (Lemma 17.9:
the line is invertible), by the zig-zag and the two closings of the line. -/
theorem linePoint_spec
    (hz : (λ_ Lo).inv ≫ (c₁ ▷ Lo) ≫ (α_ Lo Lb Lo).hom ≫ (Lo ◁ k₂) ≫ (ρ_ Lo).hom = 𝟙 Lo)
    (hs : (Lo ◁ k₂) ≫ (ρ_ Lo).hom = (α_ Lo Lb Lo).inv ≫ (k₁ ▷ Lo) ≫ (λ_ Lo).hom) (φ : Lo ⟶ A ⊗ Lo) :
    φ = (λ_ Lo).inv ≫ (linePoint c₁ k₁ φ ▷ Lo) := by
  have glue : (α_ (A ⊗ Lo) Lb Lo).hom ≫ ((A ⊗ Lo) ◁ k₂) ≫ (ρ_ (A ⊗ Lo)).hom =
      ((α_ A Lo Lb).hom ▷ Lo) ≫ ((A ◁ k₁) ▷ Lo) ≫ ((ρ_ A).hom ▷ Lo) ≫ (λ_ _).inv ≫
        (𝟙_ C ◁ 𝟙 (A ⊗ Lo)) ≫ (λ_ _).hom := by
    calc _ = (α_ (A ⊗ Lo) Lb Lo).hom ≫ (α_ A Lo (Lb ⊗ Lo)).hom ≫ (A ◁ ((Lo ◁ k₂) ≫ (ρ_ Lo).hom)) ≫
          (A ◁ 𝟙 Lo) := by monoidal
      _ = (α_ (A ⊗ Lo) Lb Lo).hom ≫ (α_ A Lo (Lb ⊗ Lo)).hom ≫
          (A ◁ ((α_ Lo Lb Lo).inv ≫ (k₁ ▷ Lo) ≫ (λ_ Lo).hom)) ≫ (A ◁ 𝟙 Lo) := by rw [hs]
      _ = _ := by monoidal
  calc φ = ((λ_ Lo).inv ≫ (c₁ ▷ Lo) ≫ (α_ Lo Lb Lo).hom ≫ (Lo ◁ k₂) ≫ (ρ_ Lo).hom) ≫ φ := by
        rw [hz, Category.id_comp]
    _ = (λ_ Lo).inv ≫ ((c₁ ≫ (φ ▷ Lb)) ▷ Lo) ≫ (α_ (A ⊗ Lo) Lb Lo).hom ≫ ((A ⊗ Lo) ◁ k₂) ≫
          (ρ_ (A ⊗ Lo)).hom := by
        simp only [Category.assoc]
        rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
          ← comp_whiskerRight_assoc]
    _ = _ := by
        rw [glue]
        simp only [linePoint, comp_whiskerRight, Category.assoc]
        monoidal

/-- **A map out of a line beside a module carries a left action through the exchange past the line** (Lemma 17.8): if
the action before the map is the exchange followed by the map and the action on its target, and the exchange carries
`a` to `b`, then the map carries the action of `a` to the action of `b`. -/
theorem lineMul_lmul {X Z Y : C} (σ : Lo ⊗ X ⟶ X ⊗ Lo) (F : Lo ⊗ Z ⟶ Y) (μ : X ⊗ Z ⟶ Z) (ν : X ⊗ Y ⟶ Y)
    (h43 : (Lo ◁ μ) ≫ F = (α_ Lo X Z).inv ≫ (σ ▷ Z) ≫ (α_ X Lo Z).hom ≫ (X ◁ F) ≫ ν)
    (a b : 𝟙_ C ⟶ X) (hab : (ρ_ Lo).inv ≫ (Lo ◁ a) ≫ σ = (λ_ Lo).inv ≫ (b ▷ Lo)) :
    (Lo ◁ ((λ_ Z).inv ≫ (a ▷ Z) ≫ μ)) ≫ F = F ≫ (λ_ Y).inv ≫ (b ▷ Y) ≫ ν := by
  have hσ : (Lo ◁ a) ≫ σ = (ρ_ Lo).hom ≫ (λ_ Lo).inv ≫ (b ▷ Lo) := by
    rw [← hab]
    simp
  calc (Lo ◁ ((λ_ Z).inv ≫ (a ▷ Z) ≫ μ)) ≫ F
      = (Lo ◁ (λ_ Z).inv) ≫ (Lo ◁ (a ▷ Z)) ≫ (α_ Lo X Z).inv ≫ (σ ▷ Z) ≫ (α_ X Lo Z).hom ≫ (X ◁ F) ≫ ν := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h43]
    _ = (Lo ◁ (λ_ Z).inv) ≫ (α_ Lo (𝟙_ C) Z).inv ≫ (((Lo ◁ a) ≫ σ) ▷ Z) ≫ (α_ X Lo Z).hom ≫ (X ◁ F) ≫ ν := by
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    _ = (Lo ◁ (λ_ Z).inv) ≫ (α_ Lo (𝟙_ C) Z).inv ≫ ((ρ_ Lo).hom ▷ Z) ≫ ((λ_ Lo).inv ▷ Z) ≫
          (α_ (𝟙_ C) Lo Z).hom ≫ ((𝟙_ C) ◁ F) ≫ (b ▷ Y) ≫ ν := by
        rw [hσ]
        simp only [comp_whiskerRight, Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    _ = F ≫ (λ_ Y).inv ≫ (b ▷ Y) ≫ ν := by
        rw [leftUnitor_inv_naturality_assoc]
        monoidal

/-- **A map out of a line beside a module carries a right action through the exchange past the line** (Lemma 17.8). -/
theorem lineMul_rmul {X Z Y : C} (σ : Lo ⊗ X ⟶ X ⊗ Lo) (F : Lo ⊗ Z ⟶ Y ⊗ Lo) (μ : Z ⊗ X ⟶ Z) (ν : Y ⊗ X ⟶ Y)
    (h42 : (Lo ◁ μ) ≫ F = (α_ Lo Z X).inv ≫ (F ▷ X) ≫ (α_ Y Lo X).hom ≫ (Y ◁ σ) ≫ (α_ Y X Lo).inv ≫ (ν ▷ Lo))
    (a b : 𝟙_ C ⟶ X) (hab : (ρ_ Lo).inv ≫ (Lo ◁ a) ≫ σ = (λ_ Lo).inv ≫ (b ▷ Lo)) :
    (Lo ◁ ((ρ_ Z).inv ≫ (Z ◁ a) ≫ μ)) ≫ F = F ≫ (((ρ_ Y).inv ≫ (Y ◁ b) ≫ ν) ▷ Lo) := by
  have hσ : (Lo ◁ a) ≫ σ = (ρ_ Lo).hom ≫ (λ_ Lo).inv ≫ (b ▷ Lo) := by
    rw [← hab]
    simp
  calc (Lo ◁ ((ρ_ Z).inv ≫ (Z ◁ a) ≫ μ)) ≫ F
      = (Lo ◁ (ρ_ Z).inv) ≫ (Lo ◁ (Z ◁ a)) ≫ (α_ Lo Z X).inv ≫ (F ▷ X) ≫ (α_ Y Lo X).hom ≫ (Y ◁ σ) ≫
          (α_ Y X Lo).inv ≫ (ν ▷ Lo) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h42]
    _ = (Lo ◁ (ρ_ Z).inv) ≫ (α_ Lo Z (𝟙_ C)).inv ≫ (F ▷ 𝟙_ C) ≫ (α_ Y Lo (𝟙_ C)).hom ≫
          (Y ◁ ((Lo ◁ a) ≫ σ)) ≫ (α_ Y X Lo).inv ≫ (ν ▷ Lo) := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (Lo ◁ (ρ_ Z).inv) ≫ (α_ Lo Z (𝟙_ C)).inv ≫ (F ▷ 𝟙_ C) ≫ (α_ Y Lo (𝟙_ C)).hom ≫
          (Y ◁ ((ρ_ Lo).hom ≫ (λ_ Lo).inv)) ≫ (α_ Y (𝟙_ C) Lo).inv ≫ ((Y ◁ b) ▷ Lo) ≫ (ν ▷ Lo) := by
        rw [hσ, ← Category.assoc ((ρ_ Lo).hom), MonoidalCategory.whiskerLeft_comp_assoc,
          associator_inv_naturality_middle_assoc]
    _ = F ≫ (((ρ_ Y).inv ≫ (Y ◁ b) ≫ ν) ▷ Lo) := by
        rw [show F ≫ (((ρ_ Y).inv ≫ (Y ◁ b) ≫ ν) ▷ Lo) = (F ≫ (ρ_ (Y ⊗ Lo)).inv) ≫ (α_ Y Lo (𝟙_ C)).hom ≫
            (Y ◁ ((ρ_ Lo).hom ≫ (λ_ Lo).inv)) ≫ (α_ Y (𝟙_ C) Lo).inv ≫ ((Y ◁ b) ▷ Lo) ≫ (ν ▷ Lo) by
              simp only [comp_whiskerRight, Category.assoc]
              monoidal,
          rightUnitor_inv_naturality]
        monoidal

/-- **A map of right modules carries a right action**: if the action before the map is the map followed by the action
on its target, the map carries the right action of `a` to that of `a`. -/
theorem lineMul_rmod {X Z Y : C} (F : Lo ⊗ Z ⟶ Y) (μ : Z ⊗ X ⟶ Z) (ν : Y ⊗ X ⟶ Y)
    (h : (Lo ◁ μ) ≫ F = (α_ Lo Z X).inv ≫ (F ▷ X) ≫ ν) (a : 𝟙_ C ⟶ X) :
    (Lo ◁ ((ρ_ Z).inv ≫ (Z ◁ a) ≫ μ)) ≫ F = F ≫ (ρ_ Y).inv ≫ (Y ◁ a) ≫ ν := by
  calc (Lo ◁ ((ρ_ Z).inv ≫ (Z ◁ a) ≫ μ)) ≫ F
      = (Lo ◁ (ρ_ Z).inv) ≫ (Lo ◁ (Z ◁ a)) ≫ (α_ Lo Z X).inv ≫ (F ▷ X) ≫ ν := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h]
    _ = (Lo ◁ (ρ_ Z).inv) ≫ (α_ Lo Z (𝟙_ C)).inv ≫ (F ▷ 𝟙_ C) ≫ (Y ◁ a) ≫ ν := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    _ = F ≫ (ρ_ Y).inv ≫ (Y ◁ a) ≫ ν := by
        rw [rightUnitor_inv_naturality_assoc]
        monoidal

end Invertible

/-- **The reading of a diagram of the palette**. -/
abbrev rd {X Y : Word (PLetter L.period)} (D : Diagram (statePalette P words).Gen X Y) : R.w X ⟶ R.w Y :=
  R.diag (fun g => stateGenH P words g) D

/-- **The zig-zag of a field line at a reading.** -/
theorem line_zigzag_read (r : Fin L.period) (dd : Bool)
    (c : (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line (-r) (!dd)))) (.letter (some (CompiledLetter.line r dd)))))
    (hc : (statePalette P words).read c = Matrix.of fun _ _ => 1) :
    (λ_ _).inv ≫ ((R.e₀.inv ≫ rd R (.gen (lineCupGen P words r dd)) ≫ (R.e _ _).hom) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ d.adjoint (R.e₀.inv ≫ rd R (.gen c) ≫ (R.e _ _).hom)) ≫ (ρ_ _).hom =
      𝟙 (R.w (.letter (some (CompiledLetter.line r dd)))) := by
  have h := diag_eq_of_read' P words R (line_zigzag P words r dd c hc)
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight, R.e₀_unitary,
    d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom] at h
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  simp only [rd, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, h0, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h

/-- **The two closings of a line agree at a reading.** -/
theorem line_cap_swap_read (r : Fin L.period) (dd : Bool)
    (c : (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line (-r) (!dd)))) (.letter (some (CompiledLetter.line r dd)))))
    (hc : (statePalette P words).read c = Matrix.of fun _ _ => 1) :
    (_ ◁ d.adjoint (R.e₀.inv ≫ rd R (.gen c) ≫ (R.e _ _).hom)) ≫ (ρ_ _).hom =
      (α_ _ _ _).inv ≫ (d.adjoint (R.e₀.inv ≫ rd R (.gen (lineCupGen P words r dd)) ≫ (R.e _ _).hom) ▷
        R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (λ_ _).hom := by
  have h := diag_eq_of_read' P words R (line_cap_swap P words r dd c hc)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, he,
    d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [rd, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, h0, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The exchange of the strand past a line at a reading**, between the tensor products of the readings. -/
abbrev swapRead (ℓ : LineLetter L.period) (o : Bool) :
    R.w (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) ⊗ R.w (.letter (some CompiledLetter.even)) ⟶
      R.w (.letter (some CompiledLetter.even)) ⊗ R.w (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) :=
  (R.e _ _).inv ≫ rd R (lineSwapDiag P words ℓ o) ≫ (R.e _ _).hom

/-- **The even weight of a line at a reading**, from the tensor product of the readings. -/
abbrev evenFieldRead (r : Fin L.period) (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    R.w (.letter (some (CompiledLetter.line r false))) ⊗ R.w (.letter (some CompiledLetter.even)) ⟶
      R.w (.letter (some CompiledLetter.even)) :=
  (R.e _ _).inv ≫ rd R (evenFieldDiagS P words r hk)

/-- **The module law of the even weight at a reading.** -/
theorem evenField_lineSwap_read (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) (o : Bool) :
    (_ ◁ mulReadA P words R) ≫ evenFieldRead R r hk =
      (α_ _ _ _).inv ≫ (swapRead R (r, false) o ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ evenFieldRead R r hk) ≫
        mulReadA P words R := by
  have h := diag_eq_of_read' P words R (evenField_lineSwap P words r hk o)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, evenFieldRead, swapRead, rd, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The cup of a line and its dual at a reading.** -/
abbrev lineCupRead (r : Fin L.period) (dd : Bool) :
    𝟙_ Q ⟶ R.w (.letter (some (CompiledLetter.line r dd))) ⊗ R.w (.letter (some (CompiledLetter.line (-r) (!dd)))) :=
  R.e₀.inv ≫ rd R (.gen (lineCupGen P words r dd)) ≫ (R.e _ _).hom

/-- **The neutral isomorphism of a field line** (Lemma 17.19: `s(l (x) a) = alpha(a) (x) l`): the point of the strand
read off from the exchange of a point past the line through the cup and the cap of the line. -/
def lineAlpha (r : Fin L.period) (dd o : Bool) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)) :=
  linePoint (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd))
    ((ρ_ _).inv ≫ (_ ◁ a) ≫ swapRead R (r, dd) o)

/-- **The exchange carries a point of the strand past the line to its neutral image** (Lemma 17.19). -/
theorem lineAlpha_spec (r : Fin L.period) (dd o : Bool) (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (ρ_ _).inv ≫ (_ ◁ a) ≫ swapRead R (r, dd) o = (λ_ _).inv ≫ (lineAlpha R r dd o a ▷ _) := by
  obtain ⟨c, hc⟩ := exists_dualCup P words r dd
  exact linePoint_spec (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd))
    (d.adjoint (R.e₀.inv ≫ rd R (.gen c) ≫ (R.e _ _).hom)) (line_zigzag_read R r dd c hc)
    (line_cap_swap_read R r dd c hc) _

/-- **The even weight carries a left multiplication of the strand to the left multiplication by the neutral
image** (Lemma 17.8: `l(l_b) a = alpha_b(a) l(l_b)`), at every reading. -/
theorem evenField_lmulA_read (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) (o : Bool)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ lmulA P words R a) ≫ evenFieldRead R r hk =
      evenFieldRead R r hk ≫ lmulA P words R (lineAlpha R r false o a) :=
  lineMul_lmul (swapRead R (r, false) o) (evenFieldRead R r hk) (mulReadA P words R) (mulReadA P words R)
    (evenField_lineSwap_read R r hk o) a _ (lineAlpha_spec R r false o a)

/-- **The odd weight of a line at a reading**, from the tensor product of the readings. -/
abbrev oddFieldRead (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    R.w (.letter (some (CompiledLetter.line r (!o)))) ⊗ R.w (.letter (some CompiledLetter.even)) ⟶
      R.w (.letter (some (CompiledLetter.odd o))) :=
  (R.e _ _).inv ≫ rd R (oddFieldDiagS P words r o hk)

/-- **The module law of the odd weight at a reading.** -/
theorem oddField_lineSwap_read (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) (o' : Bool) :
    (_ ◁ mulReadA P words R) ≫ oddFieldRead R r o hk =
      (α_ _ _ _).inv ≫ (swapRead R (r, !o) o' ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ oddFieldRead R r o hk) ≫
        leftReadX P words R o := by
  have h := diag_eq_of_read' P words R (oddField_lineSwap P words r o hk o')
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, oddFieldRead, swapRead, leftReadX, rd, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The odd weight carries a left multiplication of the strand to the left action of the neutral image**
Lemma 17.8, at every reading. -/
theorem oddField_lmulA_read (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) (o' : Bool)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ lmulA P words R a) ≫ oddFieldRead R r o hk =
      oddFieldRead R r o hk ≫ leftActX P words R o (lineAlpha R r (!o) o' a) :=
  lineMul_lmul (swapRead R (r, !o) o') (oddFieldRead R r o hk) (mulReadA P words R) (leftReadX P words R o)
    (oddField_lineSwap_read R r o hk o') a _ (lineAlpha_spec R r (!o) o' a)

/-- **The line exchange of an odd strand at a reading**, between the tensor products of the readings. -/
abbrev exchRead (ℓ : LineLetter L.period) (o : Bool) :
    R.w (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶
      R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) :=
  (R.e _ _).inv ≫ rd R (exchDiagS P words ℓ o) ≫ (R.e _ _).hom

/-- The right action of the strand on an odd strand through the split, at a reading. -/
abbrev rightReadX (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w (.letter (some CompiledLetter.even)) ⟶
      R.w (.letter (some (CompiledLetter.odd o))) :=
  (R.e _ _).inv ≫ d.adjoint (rd R (splitDiagS P words o))

/-- The exchange of the strand past a line commutes with the left action on the odd strand. -/
theorem exch_leftAct_read (ℓ : LineLetter L.period) (o o' : Bool) :
    (_ ◁ leftReadX P words R o) ≫ exchRead R ℓ o =
      (α_ _ _ _).inv ≫ (swapRead R ℓ o' ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ exchRead R ℓ o) ≫ (α_ _ _ _).inv ≫
        (leftReadX P words R o ▷ _) := by
  have h := diag_eq_of_read' P words R (exch_leftAct_lineSwap P words ℓ o o')
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [exchRead, swapRead, leftReadX, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  simp only [Category.comp_id, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The exchange of the strand past a line commutes with the right action on the odd strand. -/
theorem exch_rightAct_read (ℓ : LineLetter L.period) (o o' : Bool) :
    (_ ◁ rightReadX R o) ≫ exchRead R ℓ o =
      (α_ _ _ _).inv ≫ (exchRead R ℓ o ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ swapRead R ℓ o') ≫ (α_ _ _ _).inv ≫
        (rightReadX R o ▷ _) := by
  have h := diag_eq_of_read' P words R (exch_rightAct_lineSwap P words ℓ o o')
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [exchRead, swapRead, rightReadX, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [reassoc_of% h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

/-- **The line exchange of an odd strand carries the left action to the left action of the neutral image**
(Lemma 17.8), at every reading. -/
theorem exch_leftActX_read (ℓ : LineLetter L.period) (o o' : Bool)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ leftActX P words R o a) ≫ exchRead R ℓ o =
      exchRead R ℓ o ≫ (leftActX P words R o (lineAlpha R ℓ.1 ℓ.2 o' a) ▷ _) := by
  have h := lineMul_lmul (swapRead R ℓ o') (exchRead R ℓ o) (leftReadX P words R o)
    ((α_ _ _ _).inv ≫ (leftReadX P words R o ▷ _)) (by simpa only [Category.assoc] using exch_leftAct_read R ℓ o o')
    a _ (lineAlpha_spec R ℓ.1 ℓ.2 o' a)
  rw [leftActX_eq, leftActX_eq, h]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- **The line exchange of an odd strand carries the right action to the right action of the neutral image**
(Lemma 17.8), at every reading. -/
theorem exch_splitActX_read (ℓ : LineLetter L.period) (o o' : Bool)
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ splitActX P words R o a) ≫ exchRead R ℓ o =
      exchRead R ℓ o ≫ (splitActX P words R o (lineAlpha R ℓ.1 ℓ.2 o' a) ▷ _) := by
  have h := lineMul_rmul (swapRead R ℓ o') (exchRead R ℓ o) (rightReadX R o) (rightReadX R o)
    (exch_rightAct_read R ℓ o o') a _ (lineAlpha_spec R ℓ.1 ℓ.2 o' a)
  simp only [splitActX, rightReadX, rd, Category.assoc] at h ⊢
  exact h

/-- **The even weight is a map of right modules at a reading.** -/
theorem evenField_rmulA_read (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W))
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ rmulA P words R a) ≫ evenFieldRead R r hk = evenFieldRead R r hk ≫ rmulA P words R a := by
  refine lineMul_rmod (evenFieldRead R r hk) (mulReadA P words R) (mulReadA P words R) ?_ a
  have h := diag_eq_of_read' P words R (evenField_rightModule P words r hk)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, evenFieldRead, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The odd weight is a map of right modules at a reading**, into the right action through the split. -/
theorem oddField_splitActX_read (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W))
    (a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (_ ◁ rmulA P words R a) ≫ oddFieldRead R r o hk = oddFieldRead R r o hk ≫ splitActX P words R o a := by
  refine lineMul_rmod (oddFieldRead R r o hk) (mulReadA P words R) (rightReadX R o) ?_ a
  have h := diag_eq_of_read' P words R (oddField_rightModule P words r o hk)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, oddFieldRead, rightReadX, rd, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end SymPlGH.Evaluation.Ordinary.Palette
