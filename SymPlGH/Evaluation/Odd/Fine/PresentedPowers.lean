module

public import SymPlGH.Evaluation.Odd.Fine.PresentedLetters
public import SymPlGH.Evaluation.Odd.Chains.ChainPad
public import SymPlGH.Evaluation.Odd.Chains.LiftPad

/-!
# Tensor products of presented words (Lemma 15.16)

Lemma 15.16 (on a tensor product the left changes are applied from left to right, so that
the presentations iterate).

For padded presentations of words presented by natural families of free presentations (`PresentsL`, `NaturalPres`):

* `padLeftMapMix_eq_pair`: the two-letter left padding change is the padding change of the cabled pad factor
  `padPair χ₁ χ₂`, followed by the associator;
* `naturalPres_tensor`: the presentations of two presented letters are natural;
* `presentsL_tensor`: **the tensor of two presented words is presented** by the presentations of the two letters, read
  on `(E₁ ⊗ E₂) ⊗ Z` through the associator, and the cabled pad factor;
* `presUnit`, `naturalPres_unit`, `presentsL_unit`: the unit word is presented by the left unitors;
* `cornerChi`, `presPow`, `naturalPres_pow`, `presentsL_pow`: **the powers of a letter presenting a probe present the
  powers of the probe**, with the cabled pad factors `cornerChi`; `letterPow`, `cornerChi_corner`, `powChi_absorb`: the
  cabled pad factors of a corner letter are those of the words after the power of the corner map, and absorb the
  powers of a map absorbed by the pad factor of the letter;
* `naturalPres_corner`, `letterPow_iso`, `letterPow_proj`: presentations through a map of letters are natural, and the
range projection
  of the power of a corner map is the power of its range projection;
* `padLeftMap_corner`, `corner_unitary`, `corner_padLeftMapMix_descent`, `presentsL_corner`: a corner of a letter
absorbed by its pad factor presents
  the same padded presentation, through the restricted pad factor, which is unitary;
* `padPair_whiskerRight`, `padPair_absorb`: the cable of two pad factors is natural in the letters and absorbs what
  each factor absorbs;
* `readsL₂_conj_pass`, `readsL₂_restrict_incl`, `readsL₂_restrict_adj`: a passage conjugated by read maps is read
  conjugated, and the inclusion of a restricted presentation is read as its coordinate isometry;
* `padPair_hom`: the cable of two pad factors of words, read in the bimodules;
* `powChi_unitary`: the cabled pad factors of a power are unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section PadPairs

universe u₀ v₀

variable {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]

/-- **The cable of two pad factors is natural in the two letters.** -/
theorem padPair_whiskerRight {D₁ D₂ D₁' D₂' E X₁ X₂ : C₀} (f₁ : D₁' ⟶ D₁) (f₂ : D₂' ⟶ D₂)
    (χ₁ : D₁ ⊗ E ⟶ E ⊗ X₁) (χ₂ : D₂ ⊗ E ⟶ E ⊗ X₂) :
    ((f₁ ⊗ₘ f₂) ▷ E) ≫ padPair χ₁ χ₂ = padPair ((f₁ ▷ E) ≫ χ₁) ((f₂ ▷ E) ≫ χ₂) := by
  unfold padPair
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight, Category.assoc,
    MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.associator_naturality_middle_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_inv_naturality_left_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **The cable of two pad factors absorbs the maps of the letters that each pad factor absorbs.** -/
theorem padPair_absorb {D₁ D₂ E X₁ X₂ : C₀} {p₁ : D₁ ⟶ D₁} {p₂ : D₂ ⟶ D₂} {χ₁ : D₁ ⊗ E ⟶ E ⊗ X₁}
    {χ₂ : D₂ ⊗ E ⟶ E ⊗ X₂} (h₁ : (p₁ ▷ E) ≫ χ₁ = χ₁) (h₂ : (p₂ ▷ E) ≫ χ₂ = χ₂) :
    ((p₁ ⊗ₘ p₂) ▷ E) ≫ padPair χ₁ χ₂ = padPair χ₁ χ₂ := by
  rw [padPair_whiskerRight, h₁, h₂]

end PadPairs

section Corners

universe u₁ v₁

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear ℂ C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] (d : MonoidalDagger C₁) {M : C₁}

/-- **A corner of a letter absorbed by its pad factor**: the left padding change through the pad factor restricted to
the corner, followed by the corner map, is the padding change of the letter. -/
theorem padLeftMap_corner {D D' X : C₁} (χ : D ⊗ M ⟶ M ⊗ X) (a : D' ⟶ D)
    (habs : ((d.adjoint a ≫ a) ▷ M) ≫ χ = χ) (A H₀ : C₁) :
    padLeftMap d ((a ▷ M) ≫ χ) A H₀ ≫ (a ▷ ((M ⊗ A) ⊗ H₀)) = padLeftMap d χ A H₀ := by
  have hadj : d.adjoint χ ≫ ((d.adjoint a ≫ a) ▷ M) = d.adjoint χ := by
    have e := congrArg d.adjoint habs
    rwa [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_comp, d.adjoint_adjoint] at e
  have inner : ((α_ M X A).inv ≫ ((d.adjoint χ ≫ (d.adjoint a ▷ M)) ▷ A) ≫ (α_ D' M A).hom) ≫
      (a ▷ (M ⊗ A)) = (α_ M X A).inv ≫ (d.adjoint χ ▷ A) ≫ (α_ D M A).hom := by
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.associator_naturality_left,
      ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight, hadj]
  unfold padLeftMap
  rw [d.adjoint_comp, d.adjoint_whiskerRight, Category.assoc, ← MonoidalCategory.associator_naturality_left,
    ← MonoidalCategory.comp_whiskerRight_assoc, inner]

/-- **A pad factor restricted to a corner it absorbs is unitary** with the pad factor. -/
theorem corner_unitary {D D' X : C₁} {χ : D ⊗ M ⟶ M ⊗ X} (hχ : χ ≫ d.adjoint χ = 𝟙 _ ∧ d.adjoint χ ≫ χ = 𝟙 _)
    {a : D' ⟶ D} (ha : a ≫ d.adjoint a = 𝟙 D') (habs : ((d.adjoint a ≫ a) ▷ M) ≫ χ = χ) :
    ((a ▷ M) ≫ χ) ≫ d.adjoint ((a ▷ M) ≫ χ) = 𝟙 _ ∧ d.adjoint ((a ▷ M) ≫ χ) ≫ ((a ▷ M) ≫ χ) = 𝟙 _ := by
  rw [d.adjoint_comp, d.adjoint_whiskerRight]
  constructor
  · rw [Category.assoc, reassoc_of% hχ.1, ← MonoidalCategory.comp_whiskerRight, ha,
      MonoidalCategory.id_whiskerRight]
  · rw [Category.assoc, ← Category.assoc (d.adjoint a ▷ M), ← MonoidalCategory.comp_whiskerRight, habs, hχ.2]

/-- **A crossing descended through two pad factors descends through their restrictions to absorbed corners**, carried
by the two-letter padding changes to the corner compression of the descended map. -/
theorem corner_padLeftMapMix_descent {D₁ D₂ D₁' D₂' X₁ X₂ : C₁} {χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁} {χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂}
    (hχ₁ : χ₁ ≫ d.adjoint χ₁ = 𝟙 _ ∧ d.adjoint χ₁ ≫ χ₁ = 𝟙 _)
    (hχ₂ : χ₂ ≫ d.adjoint χ₂ = 𝟙 _ ∧ d.adjoint χ₂ ≫ χ₂ = 𝟙 _)
    {a₁ : D₁' ⟶ D₁} {a₂ : D₂' ⟶ D₂} (ha₁ : a₁ ≫ d.adjoint a₁ = 𝟙 D₁') (ha₂ : a₂ ≫ d.adjoint a₂ = 𝟙 D₂')
    (habs₁ : ((d.adjoint a₁ ≫ a₁) ▷ M) ≫ χ₁ = χ₁) (habs₂ : ((d.adjoint a₂ ≫ a₂) ▷ M) ≫ χ₂ = χ₂)
    {c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁} {g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁}
    (h : (g ▷ M) ≫ padPair χ₂ χ₁ = padPair χ₁ χ₂ ≫ (M ◁ c))
    {χ₁' : D₁' ⊗ M ⟶ M ⊗ X₁} {χ₂' : D₂' ⊗ M ⟶ M ⊗ X₂} (e₁ : χ₁' = (a₁ ▷ M) ≫ χ₁) (e₂ : χ₂' = (a₂ ▷ M) ≫ χ₂)
    (W H₀ : C₁) :
    ((M ◁ (c ▷ W)) ▷ H₀) ≫ padLeftMapMix d χ₂' χ₁' W H₀ =
      padLeftMapMix d χ₁' χ₂' W H₀ ≫ (α_ D₁' D₂' ((M ⊗ W) ⊗ H₀)).inv ≫
        (((a₁ ⊗ₘ a₂) ≫ g ≫ (d.adjoint a₂ ⊗ₘ d.adjoint a₁)) ▷ ((M ⊗ W) ⊗ H₀)) ≫ (α_ D₂' D₁' ((M ⊗ W) ⊗ H₀)).hom := by
  subst e₁ e₂
  have h' : (((a₁ ⊗ₘ a₂) ≫ g ≫ (d.adjoint a₂ ⊗ₘ d.adjoint a₁)) ▷ M) ≫ padPair ((a₂ ▷ M) ≫ χ₂) ((a₁ ▷ M) ≫ χ₁) =
      padPair ((a₁ ▷ M) ≫ χ₁) ((a₂ ▷ M) ≫ χ₂) ≫ (M ◁ c) := by
    rw [← padPair_whiskerRight, ← padPair_whiskerRight]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (d.adjoint a₂ ⊗ₘ d.adjoint a₁),
      MonoidalCategory.tensorHom_comp_tensorHom, padPair_absorb habs₂ habs₁, h]
  rw [padLeftMapMix, padLeftMapMix]
  exact padLeftMap_pair_descent (d := d) (corner_unitary d hχ₁ ha₁ habs₁) (corner_unitary d hχ₂ ha₂ habs₂) h' W H₀

end Corners

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The two-letter left padding change is the padding change of the cabled pad factor**, followed by the
associator. -/
theorem padLeftMapMix_eq_pair {M D₁ D₂ X₁ X₂ : BimCat (cornerRefFrobenius hV)} (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁)
    (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂) (W H : BimCat (cornerRefFrobenius hV)) :
    padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H =
      padLeftMap BimCat.bimMonoidalDagger (padPair χ₁ χ₂) W H ≫ (α_ D₁ D₂ ((M ⊗ W) ⊗ H)).hom := by
  rw [padLeftMapMix, padLeftMap_pair_eq]
  simp only [padLeftMap, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The associator `E₁ ⊗ (E₂ ⊗ Z) ≅ (E₁ ⊗ E₂) ⊗ Z` in the coordinates of the balanced products. -/
def balAssocMat (E₁ E₂ Z : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc E₁ (E₂ ⊗ Z)).d) (Fin (BimCat.bc (E₁ ⊗ E₂) Z).d) ℂ :=
  BimCat.mat (α_ E₁ E₂ Z).hom

/-- The associator of three coordinate sets commutes with a matrix acting on the last factor. -/
theorem permAssoc_kron {Ya Yb Z Z' : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Z]
    [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (G : Matrix Z' Z ℂ) :
    Coord.permMatrix (Equiv.prodAssoc Ya Yb Z').symm * ((1 : Matrix Ya Ya ℂ) ⊗ₖ ((1 : Matrix Yb Yb ℂ) ⊗ₖ G)) =
      ((1 : Matrix (Ya × Yb) (Ya × Yb) ℂ) ⊗ₖ G) * Coord.permMatrix (Equiv.prodAssoc Ya Yb Z).symm := by
  rw [Coord.permMatrix_mul, Coord.mul_permMatrix]
  ext ⟨⟨a, b⟩, z⟩ ⟨a', b', z'⟩
  simp [Matrix.one_apply, Matrix.submatrix_apply, Prod.ext_iff]
  split_ifs <;> simp_all

variable {E₁ E₂ : BimCat (cornerRefFrobenius hV)} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]

/-- **The presentations of two presented letters are natural**, read on `(E₁ ⊗ E₂) ⊗ Z` through the associator. -/
theorem naturalPres_tensor
    {pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ}
    {pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yb × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ}
    (nat₁ : NaturalPres R hV pres₁) (nat₂ : NaturalPres R hV pres₂) :
    NaturalPres R hV (E₁ := E₁ ⊗ E₂) (Ya := Ya × Yb)
      (fun Z => presentMix R hV pres₁ pres₂ Z * balAssocMat R hV E₁ E₂ Z) := by
  intro Z Z' f
  have hα : balAssocMat R hV E₁ E₂ Z' *
      BimCat.tmat (M := E₁ ⊗ E₂) (M' := E₁ ⊗ E₂) (1 : Matrix (E₁ ⊗ E₂).bim.ι (E₁ ⊗ E₂).bim.ι ℂ) (BimCat.mat f) =
      BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (E₂ ◁ f)) *
        balAssocMat R hV E₁ E₂ Z := by
    have e := congrArg BimCat.mat (MonoidalCategory.associator_naturality_right E₁ E₂ f)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft', BimCat.mat_whiskerLeft'] at e
    exact e
  have h1 : cutRowsFin R hV (pres₁ (E₂ ⊗ Z')) *
      BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (E₂ ◁ f)) =
      ((1 : Matrix Ya Ya ℂ) ⊗ₖ BimCat.tmat (M := E₂) (M' := E₂) (1 : Matrix E₂.bim.ι E₂.bim.ι ℂ) (BimCat.mat f)) *
        cutRowsFin R hV (pres₁ (E₂ ⊗ Z)) := nat₁ _ _ (E₂ ◁ f)
  have h2 : pres₂ Z' * BimCat.tmat (M := E₂) (M' := E₂) (1 : Matrix E₂.bim.ι E₂.bim.ι ℂ) (BimCat.mat f) =
      ((1 : Matrix Yb Yb ℂ) ⊗ₖ BimCat.mat f) * pres₂ Z := nat₂ _ _ f
  have hmix : presentMix R hV pres₁ pres₂ Z' *
      BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (E₂ ◁ f)) =
      ((1 : Matrix (Ya × Yb) (Ya × Yb) ℂ) ⊗ₖ BimCat.mat f) * presentMix R hV pres₁ pres₂ Z := by
    unfold presentMix
    rw [Matrix.mul_assoc, h1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Ya Ya ℂ) ⊗ₖ pres₂ Z'), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, h2, ← Matrix.one_mul (1 : Matrix Ya Ya ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [← Matrix.mul_assoc]
    rw [permAssoc_kron]
  calc (presentMix R hV pres₁ pres₂ Z' * balAssocMat R hV E₁ E₂ Z') *
        BimCat.tmat (M := E₁ ⊗ E₂) (M' := E₁ ⊗ E₂) (1 : Matrix (E₁ ⊗ E₂).bim.ι (E₁ ⊗ E₂).bim.ι ℂ) (BimCat.mat f)
      = (presentMix R hV pres₁ pres₂ Z' *
          BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (E₂ ◁ f))) *
          balAssocMat R hV E₁ E₂ Z := by rw [Matrix.mul_assoc, hα, ← Matrix.mul_assoc]
    _ = _ := by rw [hmix, Matrix.mul_assoc]

/-- The left unitor `𝟙 ⊗ Z ≅ Z` in the coordinates of the balanced product. -/
def balUnitMat (Z : BimCat (cornerRefFrobenius hV)) :
    Matrix Z.bim.ι (Fin (BimCat.bc (𝟙_ (BimCat (cornerRefFrobenius hV))) Z).d) ℂ :=
  BimCat.mat (λ_ Z).hom

/-- **The presentations of the unit letter**: the left unitors of the balanced products and of the coordinates. -/
def presUnit (Z : BimCat (cornerRefFrobenius hV)) :
    Matrix (PUnit × Z.bim.ι) (Fin (BimCat.bc (𝟙_ (BimCat (cornerRefFrobenius hV))) Z).d) ℂ :=
  Coord.permMatrix (Equiv.punitProd Z.bim.ι).symm * balUnitMat R hV Z

/-- The unit object has a natural presentation. -/
theorem naturalPres_unit : NaturalPres R hV (E₁ := 𝟙_ (BimCat (cornerRefFrobenius hV))) (Ya := PUnit)
    (presUnit R hV) := by
  intro Z Z' f
  have e1 : balUnitMat R hV Z' * BimCat.tmat (M := 𝟙_ (BimCat (cornerRefFrobenius hV)))
      (M' := 𝟙_ (BimCat (cornerRefFrobenius hV))) 1 (BimCat.mat f) = BimCat.mat f * balUnitMat R hV Z := by
    have e := congrArg BimCat.mat (MonoidalCategory.leftUnitor_naturality f)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at e
    exact e
  have e2 : Coord.permMatrix (Equiv.punitProd Z'.bim.ι).symm * BimCat.mat f =
      ((1 : Matrix PUnit PUnit ℂ) ⊗ₖ BimCat.mat f) * Coord.permMatrix (Equiv.punitProd Z.bim.ι).symm := by
    have e := congrArg Coord.mat (MonoidalCategory.leftUnitor_inv_naturality
      (Coord.ofMat (BimCat.mat f) : (⟨Z.bim.ι⟩ : Coord) ⟶ ⟨Z'.bim.ι⟩))
    simp only [Coord.mat_comp, Coord.mat_ofMat, Coord.mat_leftUnitor_inv, Coord.mat_whiskerLeft] at e
    exact e
  unfold presUnit
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]

section Words

open ReadWords Detectors

variable {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h : L}
  {X₁ X₂ : Words read} {E₁ E₂ : BimCat (cornerRefFrobenius hV)}
  {Pr₁ : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X₁}
  {Pr₂ : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X₂}
  {pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr₁.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ}
  {pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr₂.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ}
  {χ₁ : E₁ ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X₁}
  {χ₂ : E₂ ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X₂}

/-- **The tensor of two presented words is presented** by the presentations of the two letters read on
`(E₁ ⊗ E₂) ⊗ Z` through the associator, with the cabled pad factor. -/
theorem presentsL_tensor (h₁ : PresentsL R hV Pr₁ pres₁ χ₁) (h₂ : PresentsL R hV Pr₂ pres₂ χ₂)
    (nat₁ : NaturalPres R hV pres₁) :
    PresentsL R hV (PaddingPresentations.tensor Pr₁ Pr₂)
      (fun Z => presentMix R hV pres₁ pres₂ Z * balAssocMat R hV E₁ E₂ Z) (padPair χ₁ χ₂) := by
  intro A
  rw [tensor_presentsMix R hV h₁ h₂ nat₁ A, padLeftMapMix_eq_pair]
  simp only [padMatL, BimCat.mat_comp, balAssocMat]
  exact (Matrix.mul_assoc _ _ _).symm


/-- **Presentations through a map of letters are natural** when the presentations are. -/
theorem naturalPres_corner {E E' : BimCat (cornerRefFrobenius hV)} {Ya : Type} [Fintype Ya] [DecidableEq Ya]
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ}
    (nat : NaturalPres R hV pres) (a : E' ⟶ E) :
    NaturalPres R hV (E₁ := E') (fun Z => pres Z * BimCat.tmat (N := Z) (N' := Z) (BimCat.mat a)
      (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) := by
  intro Z Z' f
  have ex : BimCat.tmat (N := Z') (N' := Z') (BimCat.mat a) (1 : Matrix Z'.bim.ι Z'.bim.ι ℂ) *
      BimCat.tmat (M := E') (M' := E') (1 : Matrix E'.bim.ι E'.bim.ι ℂ) (BimCat.mat f) =
      BimCat.tmat (M := E) (M' := E) (1 : Matrix E.bim.ι E.bim.ι ℂ) (BimCat.mat f) *
        BimCat.tmat (N := Z) (N' := Z) (BimCat.mat a) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) := by
    have e := congrArg BimCat.mat (MonoidalCategory.whisker_exchange a f)
    rw [BimCat.mat_comp, BimCat.mat_comp] at e
    exact e
  have n := nat Z Z' f
  simp only [Matrix.mul_assoc]
  rw [ex, ← Matrix.mul_assoc (pres Z'), n, Matrix.mul_assoc]

/-- **The unit word is presented** by the left unitors, with the pad factor `λ ≫ ρ⁻¹`. -/
theorem presentsL_unit (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g) :
    PresentsL R hV (PaddingPresentations.unit (κ := BimCat.wordCoordReading read) lc rc) (presUnit R hV)
      ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv) := by
  intro A
  have hadj : BimCat.bimMonoidalDagger.adjoint ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv) =
      (ρ_ (read m)).hom ≫ (λ_ (read m)).inv := by
    rw [BimCat.bimMonoidalDagger.adjoint_comp, BimCat.bimMonoidalDagger.adjoint_leftUnitor,
      ← BimCat.bimMonoidalDagger.adjoint_rightUnitor, BimCat.bimMonoidalDagger.adjoint_adjoint]
  have hpad : padLeftMap BimCat.bimMonoidalDagger ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv)
        (SymPlGH.Decision.Spaces.Words.real read A) (read h) ≫
      (λ_ ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h)).hom =
      (read m ◁ (λ_ (SymPlGH.Decision.Spaces.Words.real read A)).hom) ▷ read h := by
    rw [padLeftMap, hadj]
    monoidal
  have e : balUnitMat R hV ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) *
      padMatL (padLeftMap BimCat.bimMonoidalDagger ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv)
        (SymPlGH.Decision.Spaces.Words.real read A) (read h)) =
      BimCat.mat ((read m ◁ (λ_ (SymPlGH.Decision.Spaces.Words.real read A)).hom) ▷ read h) := by
    have e' := congrArg BimCat.mat hpad
    rw [BimCat.mat_comp] at e'
    exact e'
  have e2 : presUnit R hV ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) *
      padMatL (padLeftMap BimCat.bimMonoidalDagger ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv)
        (SymPlGH.Decision.Spaces.Words.real read A) (read h)) =
      Coord.permMatrix (Equiv.punitProd ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι).symm *
        BimCat.mat ((read m ◁ (λ_ (SymPlGH.Decision.Spaces.Words.real read A)).hom) ▷ read h) := by
    rw [presUnit, Matrix.mul_assoc, e]
  exact e2.symm

/-- **A letter restricted to a corner absorbed by its pad factor presents the same padded presentation**, through the
presentations of the letter after the corner map and the restricted pad factor. -/
theorem presentsL_corner {X : Words read}
    {Pr : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X}
    {E E' : BimCat (cornerRefFrobenius hV)}
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ}
    {χ : E ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X} (hPr : PresentsL R hV Pr pres χ)
    (a : E' ⟶ E) (habs : ((BimCat.bimMonoidalDagger.adjoint a ≫ a) ▷ read m) ≫ χ = χ) :
    PresentsL R hV Pr (fun Z => pres Z * BimCat.tmat (N := Z) (N' := Z) (BimCat.mat a) (1 : Matrix Z.bim.ι Z.bim.ι ℂ))
      ((a ▷ read m) ≫ χ) := by
  intro A
  have e := congrArg BimCat.mat
    (padLeftMap_corner BimCat.bimMonoidalDagger χ a habs (SymPlGH.Decision.Spaces.Words.real read A) (read h))
  rw [BimCat.mat_comp] at e
  rw [hPr A, Matrix.mul_assoc]
  exact congrArg (fun B => pres ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) * B) e.symm

section Power

variable {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act}
  (s : D.ProbeSide) (Pr : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) s.probe.obj)
  {E : BimCat (cornerRefFrobenius hV)}
  (pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ)

/-- **The cabled pad factors of the powers of a letter presenting a probe**: `λ ρ⁻¹` on the unit, then the cable of
the pad factor of the letter with those of the lower power. -/
def cornerChi (χ : E ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read s.probe.obj) :
    ∀ n, padPow (C := BimCat (cornerRefFrobenius hV)) E n ⊗ read m ⟶
      read m ⊗ SymPlGH.Decision.Spaces.Words.real read (s.power n)
  | 0 => (λ_ (read m)).hom ≫ (ρ_ (read m)).inv
  | n + 1 => padPair χ (cornerChi χ n)

/-- **The presentations of the powers of a presented letter**: the unit presentation, then the presentations of
`E ⊗ Eⁿ` through the associator. -/
def presPow : ∀ n (Z : BimCat (cornerRefFrobenius hV)),
    Matrix ((PaddingPresentations.power s Pr n).Xo.ι × Z.bim.ι)
      (Fin (BimCat.bc (padPow (C := BimCat (cornerRefFrobenius hV)) E n) Z).d) ℂ
  | 0 => presUnit R hV
  | n + 1 => fun Z => presentMix R hV pres (presPow n) Z *
      balAssocMat R hV E (padPow (C := BimCat (cornerRefFrobenius hV)) E n) Z

/-- Natural families of presentations are closed under powers. -/
theorem naturalPres_pow (nat : NaturalPres R hV pres) :
    ∀ n, NaturalPres R hV (presPow R hV s Pr pres n)
  | 0 => naturalPres_unit R hV
  | n + 1 => naturalPres_tensor R hV nat (naturalPres_pow nat n)

/-- **The powers of a presented probe are presented**, with the cabled pad factors. -/
theorem presentsL_pow {χ : E ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read s.probe.obj}
    (hPr : PresentsL R hV Pr pres χ) (nat : NaturalPres R hV pres) :
    ∀ n, PresentsL R hV (PaddingPresentations.power s Pr n) (presPow R hV s Pr pres n) (cornerChi R hV s χ n)
  | 0 => presentsL_unit R hV Pr.left_cancel Pr.right_cancel
  | n + 1 => presentsL_tensor R hV hPr (presentsL_pow hPr nat n) nat

/-- **The power of a map of letters**, from the powers of one letter to those of another. -/
def letterPow {D₁ : Words read} (a : E ⟶ SymPlGH.Decision.Spaces.Words.real read D₁) :
    ∀ n, padPow (C := BimCat (cornerRefFrobenius hV)) E n ⟶
      SymPlGH.Decision.Spaces.Words.real read (padPow (C := Words read) D₁ n)
  | 0 => 𝟙 _
  | n + 1 => a ⊗ₘ letterPow a n

/-- **The cabled pad factors of the powers of a corner letter are those of the words after the power of the corner
map.** -/
theorem cornerChi_corner {D₁ : Words read} (a : E ⟶ SymPlGH.Decision.Spaces.Words.real read D₁)
    (χ : D₁ ⊗ .letter m ⟶ .letter m ⊗ s.probe.obj) :
    ∀ n, cornerChi R hV s ((a ▷ read m) ≫ χ.hom) n = (letterPow R hV a n ▷ read m) ≫ (powChi s χ n).hom
  | 0 => by
    change (λ_ (read m)).hom ≫ (ρ_ (read m)).inv = (𝟙 _ ▷ read m) ≫ ((λ_ (read m)).hom ≫ (ρ_ (read m)).inv)
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  | n + 1 => by
    change padPair ((a ▷ read m) ≫ χ.hom) (cornerChi R hV s ((a ▷ read m) ≫ χ.hom) n) =
      ((a ⊗ₘ letterPow R hV a n) ▷ read m) ≫ padPair χ.hom (powChi s χ n).hom
    rw [cornerChi_corner a χ n, padPair_whiskerRight]

/-- **The power of an endomorphism of a word.** -/
def wordPow {D₁ : Words read} (q : D₁ ⟶ D₁) : ∀ n, padPow (C := Words read) D₁ n ⟶ padPow (C := Words read) D₁ n
  | 0 => 𝟙 _
  | n + 1 => q ⊗ₘ wordPow q n

/-- **The cabled pad factors of the powers absorb the powers of a map that the pad factor of the letter absorbs.** -/
theorem powChi_absorb {D₁ : Words read} {q : D₁ ⟶ D₁} {χ : D₁ ⊗ .letter m ⟶ .letter m ⊗ s.probe.obj}
    (hq : (q ▷ _) ≫ χ = χ) :
    ∀ n, (wordPow R hV q n ▷ _) ≫ powChi s χ n = powChi s χ n
  | 0 => by
    change (𝟙 _ ▷ _) ≫ powChi s χ 0 = powChi s χ 0
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  | n + 1 => by
    change ((q ⊗ₘ wordPow R hV q n) ▷ _) ≫ padPair χ (powChi s χ n) = padPair χ (powChi s χ n)
    exact padPair_absorb hq (powChi_absorb hq n)

/-- The range projection of the power of a corner map is the power of its range projection. -/
theorem letterPow_proj {D₁ : Words read} (a : E ⟶ SymPlGH.Decision.Spaces.Words.real read D₁) :
    ∀ n, BimCat.bimMonoidalDagger.adjoint (letterPow R hV a n) ≫ letterPow R hV a n =
      (wordPow R hV (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint a ≫ a) : D₁ ⟶ D₁) n).hom
  | 0 => by
    change BimCat.bimMonoidalDagger.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [BimCat.bimMonoidalDagger.adjoint_id, Category.comp_id]
  | n + 1 => by
    change BimCat.bimMonoidalDagger.adjoint (a ⊗ₘ letterPow R hV a n) ≫ (a ⊗ₘ letterPow R hV a n) =
      (BimCat.bimMonoidalDagger.adjoint a ≫ a) ⊗ₘ (wordPow R hV
        (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint a ≫ a) : D₁ ⟶ D₁) n).hom
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', MonoidalCategory.tensorHom_comp_tensorHom, letterPow_proj a n]

/-- The power of an isometric corner map is an isometry. -/
theorem letterPow_iso {D₁ : Words read} {a : E ⟶ SymPlGH.Decision.Spaces.Words.real read D₁}
    (ha : a ≫ BimCat.bimMonoidalDagger.adjoint a = 𝟙 E) :
    ∀ n, letterPow R hV a n ≫ BimCat.bimMonoidalDagger.adjoint (letterPow R hV a n) = 𝟙 _
  | 0 => by
    change 𝟙 _ ≫ BimCat.bimMonoidalDagger.adjoint (𝟙 _) = 𝟙 _
    rw [BimCat.bimMonoidalDagger.adjoint_id, Category.comp_id]
  | n + 1 => by
    change (a ⊗ₘ letterPow R hV a n) ≫ BimCat.bimMonoidalDagger.adjoint (a ⊗ₘ letterPow R hV a n) = 𝟙 _
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', MonoidalCategory.tensorHom_comp_tensorHom, ha,
      letterPow_iso ha n, MonoidalCategory.id_tensorHom_id]

end Power

end Words


/-! ### Readings through restricted presentations -/

section Restrict

universe u v

open Detectors Detectors.PaddingPresentations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}
  {X X' : C} (P' : PaddingPresentations κ M H X') (ι : X ⟶ X') (iso : ι ≫ d.adjoint ι = 𝟙 X) {Xo : Coord}
  (u : Xo ⟶ P'.Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) =
    (P'.presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (P'.presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ (d.adjoint ι ≫ ι))) ▷ H) =
    (P'.presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (P'.presR A).inv)

/-- **A passage conjugated by read maps is read conjugated**: if `ι`, `ι'` are read as `u`, `u'` and `Ξ` as `T`, then
`(ι ⊗ 1) Ξ (1 ⊗ ι')` is read as `(u ⊗ 1) T (1 ⊗ u')`. -/
theorem readsL₂_conj_pass {X X' Y : C} {Pr : PaddingPresentations κ M H X} {P' : PaddingPresentations κ M H X'}
    (Q : PaddingPresentations κ M H Y) {ι : X ⟶ X'} {ι' : X' ⟶ X} {u : Pr.Xo ⟶ P'.Xo} {u' : P'.Xo ⟶ Pr.Xo}
    (h₁ : ReadsL₂ Pr P' ι u) (h₂ : ReadsL₂ P' Pr ι' u') {Ξ : X' ⊗ Y ⟶ Y ⊗ X'} {T : P'.Xo ⊗ Q.Xo ⟶ Q.Xo ⊗ P'.Xo}
    (hT : ReadsL₂ (tensor P' Q) (tensor Q P') Ξ T) :
    ReadsL₂ (tensor Pr Q) (tensor Q Pr) ((ι ▷ Y) ≫ Ξ ≫ (Y ◁ ι')) ((u ▷ Q.Xo) ≫ T ≫ (Q.Xo ◁ u')) := by
  intro A
  rw [comp_whiskerRight, comp_whiskerRight, ← κ.map_pad_comp, ← κ.map_pad_comp, readsL₂_whiskerRight Q h₁ A, hT A,
    readsL₂_whiskerLeft Q h₂ A]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor Pr Q).presL A).hom ≫ f ▷ κ.obj ((M ⊗ A) ⊗ H) ≫ ((tensor Q Pr).presL A).inv)
    (Category.assoc _ _ _)

/-- **The inclusion of a restricted presentation is read as its coordinate isometry.** -/
theorem readsL₂_restrict_incl : ReadsL₂ (restrict P' ι iso u uiso hL hR) P' ι u := by
  intro A
  have e : (P'.presL A).hom ≫ (Coord.dagger.adjoint u ▷ _) ≫ (u ▷ _) ≫ (P'.presL A).inv =
      κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) := by
    rw [hL A, comp_whiskerRight (Coord.dagger.adjoint u) u, Category.assoc]
  change κ.map ((M ◁ (ι ▷ A)) ▷ H) =
    (κ.map ((M ◁ (ι ▷ A)) ▷ H) ≫ (P'.presL A).hom ≫ (Coord.dagger.adjoint u ▷ _)) ≫ (u ▷ _) ≫ (P'.presL A).inv
  simp only [Category.assoc]
  rw [e, κ.map_pad_comp, ← comp_whiskerRight, reassoc_of% iso]

/-- **The adjoint of the inclusion of a restricted presentation is read as the adjoint coordinate isometry.** -/
theorem readsL₂_restrict_adj :
    ReadsL₂ P' (restrict P' ι iso u uiso hL hR) (d.adjoint ι) (Coord.dagger.adjoint u) :=
  readsL₂_adjoint (readsL₂_restrict_incl P' ι iso u uiso hL hR)


/-- **The cabled pad factors of a power are unitary** with the pad factor of the probe. -/
theorem powChi_unitary {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide) {E D₁ : C}
    {χ : D₁ ⊗ E ⟶ E ⊗ s.probe.obj} (hχ : χ ≫ d.adjoint χ = 𝟙 _ ∧ d.adjoint χ ≫ χ = 𝟙 _) :
    ∀ n, powChi s χ n ≫ d.adjoint (powChi s χ n) = 𝟙 _ ∧ d.adjoint (powChi s χ n) ≫ powChi s χ n = 𝟙 _
  | 0 => by
    change ((λ_ E).hom ≫ (ρ_ E).inv) ≫ d.adjoint ((λ_ E).hom ≫ (ρ_ E).inv) = 𝟙 _ ∧
      d.adjoint ((λ_ E).hom ≫ (ρ_ E).inv) ≫ ((λ_ E).hom ≫ (ρ_ E).inv) = 𝟙 _
    rw [d.adjoint_comp, d.adjoint_leftUnitor, ← d.adjoint_rightUnitor, d.adjoint_adjoint]
    simp
  | n + 1 => padPair_unitary (d := d) hχ (powChi_unitary s hχ n)

end Restrict

end SymPlGH.Evaluation.Odd.Fine
