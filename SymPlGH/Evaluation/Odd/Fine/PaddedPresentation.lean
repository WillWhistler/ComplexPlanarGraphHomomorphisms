module

public import SymPlGH.Evaluation.Odd.Fine.LetterPresentation
public import SymPlGH.Evaluation.Odd.Chains.WordCoordReading
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Chains.ChainMate
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The padded presentations of the descended probe (Lemma 15.16)

The proof of Lemma 15.16, the padding: with `M := pW`, `H := Wᵛp`, the product `Z_T := M T H` is
a `pK`-bimodule. `pP = p𝒜` is free on the left with the presentation `pK ⊗ D_L`, and on the right
with `D_L ⊗ pK` through the old passage; with Lemma 15.16 (the unitary Morita factor
`χ : D ⊗ M → M ⊗ P` of the descended probe) and Lemma 15.16 (its mate through `Mᵛ`).

* `padLeftMap`, `padRightMap`: the changes `(M ⊗ (X ⊗ A)) ⊗ H → D ⊗ ((M ⊗ A) ⊗ H)` through the inverse
  of a passage `χ : D ⊗ M → M ⊗ X`, and `(M ⊗ (A ⊗ X)) ⊗ H → ((M ⊗ A) ⊗ H) ⊗ D` through the inverse of
  a passage `χ' : H ⊗ D → X ⊗ H`, in any monoidal dagger category: unitary when the passages are, and
  natural in `A`;
* `presentCutRight`, `presentCutRight_unitary`, `presentCutRight_natural`: the right free presentation
  of the cut `D ↪ F(P)` of an opened carrier by a position `z`: the coordinates of `Z ⊗_K D` are those of
  `Z ⊗ Y` when `z` acts as the identity on the right of `Z`;
* `padPresentL`, `padPresentR` (with `_unitary`, `_natural`): the padded presentations of a probe `X`
  with a Morita factor through the cut `D`: the coordinates of `(M ⊗ (X ⊗ A)) ⊗ H` are those of
  `Y ⊗ ((M ⊗ A) ⊗ H)`, and those of `(M ⊗ (A ⊗ X)) ⊗ H` those of `((M ⊗ A) ⊗ H) ⊗ Y`, unitarily and
  naturally in `A`, when `z` acts as the identity on the left of `M` and on the right of `H`;
* `wordPadding`: the padded presentations (`Detectors.PaddingPresentations`) of a probe letter in the
  coordinate reading of words in letters read as bimodules;
* `Shores.chainPadding`: **the padding at a shore** of shores on one wire: the descended probe `P` of the shore
  with the pads `M`, `Mᵛ`, the left presentation through `χ`, the right one through its mate along the
  evaluation of `E = M Mᵛ` (`evMate`, unitary by `evMate_chi_unitary`), given the corner `D` as the cut
  of an opened carrier by the position of the seed; `chainPadding` is the case of the two shores of the support
  pair.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section PadMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {D M H X : C}

/-- **The left padding change** `(M ⊗ (X ⊗ A)) ⊗ H → D ⊗ ((M ⊗ A) ⊗ H)` through the inverse of a
passage `χ : D ⊗ M → M ⊗ X`. -/
def padLeftMap (χ : D ⊗ M ⟶ M ⊗ X) (A H : C) : (M ⊗ (X ⊗ A)) ⊗ H ⟶ D ⊗ ((M ⊗ A) ⊗ H) :=
  (((α_ M X A).inv ≫ (d.adjoint χ ▷ A) ≫ (α_ D M A).hom) ▷ H) ≫ (α_ D (M ⊗ A) H).hom

/-- The adjoint of the left padding map, written through associators and `χ`. -/
theorem adjoint_padLeftMap (χ : D ⊗ M ⟶ M ⊗ X) (A H : C) :
    d.adjoint (padLeftMap d χ A H) =
      (α_ D (M ⊗ A) H).inv ≫ (((α_ D M A).inv ≫ (χ ▷ A) ≫ (α_ M X A).hom) ▷ H) := by
  simp only [padLeftMap, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]

/-- The left padding map of a unitary `χ` is unitary. -/
theorem padLeftMap_unitary (χ : D ⊗ M ⟶ M ⊗ X)
    (hχ : χ ≫ d.adjoint χ = 𝟙 _ ∧ d.adjoint χ ≫ χ = 𝟙 _) (A H : C) :
    padLeftMap d χ A H ≫ d.adjoint (padLeftMap d χ A H) = 𝟙 _ ∧
      d.adjoint (padLeftMap d χ A H) ≫ padLeftMap d χ A H = 𝟙 _ := by
  rw [adjoint_padLeftMap]
  constructor
  · rw [padLeftMap, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hχ.2, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
      id_whiskerRight]
  · rw [padLeftMap, Category.assoc, ← comp_whiskerRight_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hχ.1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The left padding map is natural in the padded object. -/
theorem padLeftMap_natural (χ : D ⊗ M ⟶ M ⊗ X) {A B : C} (f : A ⟶ B) (H : C) :
    ((M ◁ (X ◁ f)) ▷ H) ≫ padLeftMap d χ B H = padLeftMap d χ A H ≫ (D ◁ ((M ◁ f) ▷ H)) := by
  rw [padLeftMap, padLeftMap, ← comp_whiskerRight_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle]

/-- **The right padding change** `(M ⊗ (A ⊗ X)) ⊗ H → ((M ⊗ A) ⊗ H) ⊗ D` through the inverse of a
passage `χ' : H ⊗ D → X ⊗ H`. -/
def padRightMap (χ' : H ⊗ D ⟶ X ⊗ H) (M A : C) : (M ⊗ (A ⊗ X)) ⊗ H ⟶ ((M ⊗ A) ⊗ H) ⊗ D :=
  ((α_ M A X).inv ▷ H) ≫ (α_ (M ⊗ A) X H).hom ≫ ((M ⊗ A) ◁ d.adjoint χ') ≫ (α_ (M ⊗ A) H D).inv

/-- The adjoint of the right pad map is computed from `χ'` by associators and whiskering. -/
theorem adjoint_padRightMap (χ' : H ⊗ D ⟶ X ⊗ H) (M A : C) :
    d.adjoint (padRightMap d χ' M A) =
      (α_ (M ⊗ A) H D).hom ≫ ((M ⊗ A) ◁ χ') ≫ (α_ (M ⊗ A) X H).inv ≫ ((α_ M A X).hom ▷ H) := by
  simp only [padRightMap, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    d.adjoint_associator, adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]

/-- The right padding map of a unitary `χ'` is unitary. -/
theorem padRightMap_unitary (χ' : H ⊗ D ⟶ X ⊗ H)
    (hχ : χ' ≫ d.adjoint χ' = 𝟙 _ ∧ d.adjoint χ' ≫ χ' = 𝟙 _) (M A : C) :
    padRightMap d χ' M A ≫ d.adjoint (padRightMap d χ' M A) = 𝟙 _ ∧
      d.adjoint (padRightMap d χ' M A) ≫ padRightMap d χ' M A = 𝟙 _ := by
  rw [adjoint_padRightMap]
  constructor
  · simp only [padRightMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hχ.2, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  · simp only [padRightMap, Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hχ.1,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The right padding map is natural in the padded object. -/
theorem padRightMap_natural (χ' : H ⊗ D ⟶ X ⊗ H) (M : C) {A B : C} (f : A ⟶ B) :
    ((M ◁ (f ▷ X)) ▷ H) ≫ padRightMap d χ' M B = padRightMap d χ' M A ≫ (((M ◁ f) ▷ H) ▷ D) := by
  rw [padRightMap, padRightMap, ← comp_whiskerRight_assoc, associator_inv_naturality_middle,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

end PadMaps

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (Z : BimCat (cornerRefFrobenius hV))

section CutRight

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The cut of an opened carrier, whiskered on the left by a bimodule on which the position acts
trivially on the right, is unitary**. -/
theorem cut_whiskerLeft_unitary (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (hZ : unitRight z Z = 𝟙 Z) :
    (Z ◁ ι) ≫ (Z ◁ BimCat.adj ι) = 𝟙 _ ∧ (Z ◁ BimCat.adj ι) ≫ (Z ◁ ι) = 𝟙 _ := by
  constructor
  · rw [← whiskerLeft_comp, iso, whiskerLeft_id]
  · rw [← whiskerLeft_comp, range, whiskerLeft_unitLeft, hZ, id_whiskerRight]

/-- **The free presentation of a cut of an opened carrier on the right** (the padding of Lemma 15.16: `pP`
is free "on the right with `D_L ⊗ pK` through the old passage"): the coordinates of `Z ⊗_K D`,
`D ↪ F(P)` the cut by a position, are those of `Z ⊗ Y` when the position acts as the identity on the
right of `Z`. -/
def presentCutRight : Matrix (Z.bim.ι × Y) (Fin (BimCat.bc Z D).d) ℂ :=
  presentRight R hV hp P Z pP * BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι)

/-- When `ι` is an isometry onto the range given by the unit, and `z` acts trivially on `Z`, the
    right cut presentation matrix is unitary. -/
theorem presentCutRight_unitary (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (hZ : unitRight z Z = 𝟙 Z) :
    presentCutRight R hV hp P Z pP ι * (presentCutRight R hV hp P Z pP ι)ᴴ = 1 ∧
      (presentCutRight R hV hp P Z pP ι)ᴴ * presentCutRight R hV hp P Z pP ι = 1 := by
  obtain ⟨u1, u2⟩ := cut_whiskerLeft_unitary R hV hp P Z pP ι iso range hZ
  have m1 := congrArg BimCat.mat u1
  have m2 := congrArg BimCat.mat u2
  rw [BimCat.mat_comp, BimCat.mat_id, BimCat.mat_whiskerLeft', BimCat.mat_whiskerLeft', BimCat.mat_adj] at m1 m2
  have adjT : (BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι))ᴴ =
      BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι)ᴴ := by
    rw [BimCat.tmat_conjTranspose, Matrix.conjTranspose_one]
  have m1' : BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι)ᴴ *
      BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι) = 1 := m1
  have m2' : BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι) *
      BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι)ᴴ = 1 := m2
  obtain ⟨l1, l2⟩ := presentRight_unitary R hV hp P Z pP
  constructor
  · rw [presentCutRight, Matrix.conjTranspose_mul, adjT, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (presentRight R hV hp P Z pP)ᴴ, m2', Matrix.one_mul, l1]
  · rw [presentCutRight, Matrix.conjTranspose_mul, adjT, Matrix.mul_assoc,
      ← Matrix.mul_assoc (presentRight R hV hp P Z pP)ᴴ, l2, Matrix.one_mul, m1']

/-- **The right free presentation of a cut is natural in `Z`**. -/
theorem presentCutRight_natural {Z' : BimCat (cornerRefFrobenius hV)} (f : Z ⟶ Z') :
    presentCutRight R hV hp P Z' pP ι * BimCat.tmat (N := D) (N' := D) (BimCat.mat f) (1 : Matrix D.bim.ι D.bim.ι ℂ) =
      (BimCat.mat f ⊗ₖ (1 : Matrix Y Y ℂ)) * presentCutRight R hV hp P Z pP ι := by
  have ex := congrArg BimCat.mat (MonoidalCategory.whisker_exchange f ι)
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft', BimCat.mat_whiskerLeft',
    BimCat.mat_whiskerRight', BimCat.mat_whiskerRight'] at ex
  have ex' : BimCat.tmat (M := Z') (M' := Z') (1 : Matrix Z'.bim.ι Z'.bim.ι ℂ) (BimCat.mat ι) *
      BimCat.tmat (N := D) (N' := D) (BimCat.mat f) (1 : Matrix D.bim.ι D.bim.ι ℂ) =
      BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP) (BimCat.mat f)
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) *
        BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) (BimCat.mat ι) := ex.symm
  rw [presentCutRight, presentCutRight, Matrix.mul_assoc, ex', ← Matrix.mul_assoc, presentRight_natural,
    Matrix.mul_assoc]

end CutRight

variable {R hV} in
/-- The matrix of a unitary map of bimodules is unitary. -/
private theorem mat_unitary {X X' : BimCat (cornerRefFrobenius hV)} (f : X ⟶ X')
    (h : f ≫ BimCat.adj f = 𝟙 _ ∧ BimCat.adj f ≫ f = 𝟙 _) :
    BimCat.mat f * (BimCat.mat f)ᴴ = 1 ∧ (BimCat.mat f)ᴴ * BimCat.mat f = 1 := by
  have m1 := congrArg BimCat.mat h.1
  have m2 := congrArg BimCat.mat h.2
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id] at m1 m2
  exact ⟨m2, m1⟩

private theorem unitary_mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {A : Matrix α β ℂ} {B : Matrix β γ ℂ}
    (hA : A * Aᴴ = 1 ∧ Aᴴ * A = 1) (hB : B * Bᴴ = 1 ∧ Bᴴ * B = 1) :
    A * B * (A * B)ᴴ = 1 ∧ (A * B)ᴴ * (A * B) = 1 :=
  have h := SymPlGH.Decision.Spaces.Pair.unitary_mul ⟨hA.2, hA.1⟩ ⟨hB.2, hB.1⟩
  ⟨h.2, h.1⟩

variable {R hV} in
/-- The matrix of a map into a balanced product `D ⊗ W`, indexed by the coordinates of the product. -/
def padMatL {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W) :
    Matrix (Fin (BimCat.bc D W).d) X.bim.ι ℂ :=
  BimCat.mat f

variable {R hV} in
private theorem padMatL_unitary {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W)
    (h : f ≫ BimCat.adj f = 𝟙 _ ∧ BimCat.adj f ≫ f = 𝟙 _) :
    padMatL f * (padMatL f)ᴴ = 1 ∧ (padMatL f)ᴴ * padMatL f = 1 :=
  mat_unitary f h

variable {R hV} in
private theorem padMatL_natural {X X' D W W' : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W)
    (f' : X' ⟶ D ⊗ W') (a : X ⟶ X') (g : W ⟶ W') (e : a ≫ f' = f ≫ (D ◁ g)) :
    padMatL f' * BimCat.mat a =
      BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat g) * padMatL f := by
  have m := congrArg BimCat.mat e
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at m
  exact m

variable {R hV} in
/-- The matrix of a map into a balanced product `W ⊗ D`, indexed by the coordinates of the product. -/
def padMatR {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D) :
    Matrix (Fin (BimCat.bc W D).d) X.bim.ι ℂ :=
  BimCat.mat f

variable {R hV} in
private theorem padMatR_unitary {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D)
    (h : f ≫ BimCat.adj f = 𝟙 _ ∧ BimCat.adj f ≫ f = 𝟙 _) :
    padMatR f * (padMatR f)ᴴ = 1 ∧ (padMatR f)ᴴ * padMatR f = 1 :=
  mat_unitary f h

variable {R hV} in
private theorem padMatR_natural {X X' D W W' : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D)
    (f' : X' ⟶ W' ⊗ D) (a : X ⟶ X') (g : W ⟶ W') (e : a ≫ f' = f ≫ (g ▷ D)) :
    padMatR f' * BimCat.mat a =
      BimCat.tmat (N := D) (N' := D) (BimCat.mat g) (1 : Matrix D.bim.ι D.bim.ι ℂ) * padMatR f := by
  have m := congrArg BimCat.mat e
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerRight'] at m
  exact m

section Padded

variable {D M H X : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The padded left presentation of a descended probe** (the padding of Lemma 15.16): through
the Morita factor `χ : D ⊗ M → M ⊗ X` and the free presentation of the cut `D` of the opened
carrier, the coordinates of `(M ⊗ (X ⊗ A)) ⊗ H` are those of `Y ⊗ ((M ⊗ A) ⊗ H)`. -/
def padPresentL (χ : D ⊗ M ⟶ M ⊗ X) (A H : BimCat (cornerRefFrobenius hV)) :
    Matrix (Y × ((M ⊗ A) ⊗ H).bim.ι) ((M ⊗ (X ⊗ A)) ⊗ H).bim.ι ℂ :=
  presentCut R hV hp P ((M ⊗ A) ⊗ H) pP ι * padMatL (padLeftMap BimCat.bimMonoidalDagger χ A H)

/-- The left padded presentation of a cut opened carrier is unitary. -/
theorem padPresentL_unitary (χ : D ⊗ M ⟶ M ⊗ X)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hM : unitLeft z M = 𝟙 M) (A H : BimCat (cornerRefFrobenius hV)) :
    padPresentL R hV hp P pP ι χ A H * (padPresentL R hV hp P pP ι χ A H)ᴴ = 1 ∧
      (padPresentL R hV hp P pP ι χ A H)ᴴ * padPresentL R hV hp P pP ι χ A H = 1 := by
  have hZ : unitLeft z ((M ⊗ A) ⊗ H) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight, hM, id_whiskerRight, id_whiskerRight]
  exact unitary_mul (presentCut_unitary R hV hp P ((M ⊗ A) ⊗ H) pP ι iso range pF hZ)
    (padMatL_unitary _ (padLeftMap_unitary BimCat.bimMonoidalDagger χ hχ A H))

/-- The left padded presentation is natural in the padded bimodule. -/
theorem padPresentL_natural (χ : D ⊗ M ⟶ M ⊗ X) {A B : BimCat (cornerRefFrobenius hV)} (f : A ⟶ B)
    (H : BimCat (cornerRefFrobenius hV)) :
    padPresentL R hV hp P pP ι χ B H * BimCat.mat ((M ◁ (X ◁ f)) ▷ H) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat ((M ◁ f) ▷ H)) * padPresentL R hV hp P pP ι χ A H := by
  rw [padPresentL, padPresentL, Matrix.mul_assoc,
    padMatL_natural _ _ _ _ (padLeftMap_natural BimCat.bimMonoidalDagger χ f H), ← Matrix.mul_assoc,
    presentCut_natural, Matrix.mul_assoc]

/-- **The padded right presentation of a descended probe** (the padding of Lemma 15.16): through
the mate `χ' : H ⊗ D → X ⊗ H` of the Morita factor and the right free presentation of the cut `D`,
the coordinates of `(M ⊗ (A ⊗ X)) ⊗ H` are those of `((M ⊗ A) ⊗ H) ⊗ Y`. -/
def padPresentR (χ' : H ⊗ D ⟶ X ⊗ H) (M A : BimCat (cornerRefFrobenius hV)) :
    Matrix (((M ⊗ A) ⊗ H).bim.ι × Y) ((M ⊗ (A ⊗ X)) ⊗ H).bim.ι ℂ :=
  presentCutRight R hV hp P ((M ⊗ A) ⊗ H) pP ι * padMatR (padRightMap BimCat.bimMonoidalDagger χ' M A)

/-- The right padded presentation of a cut opened carrier is unitary. -/
theorem padPresentR_unitary (χ' : H ⊗ D ⟶ X ⊗ H)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (hH : unitRight z H = 𝟙 H)
    (M A : BimCat (cornerRefFrobenius hV)) :
    padPresentR R hV hp P pP ι χ' M A * (padPresentR R hV hp P pP ι χ' M A)ᴴ = 1 ∧
      (padPresentR R hV hp P pP ι χ' M A)ᴴ * padPresentR R hV hp P pP ι χ' M A = 1 := by
  have hZ : unitRight z ((M ⊗ A) ⊗ H) = 𝟙 _ := by
    rw [MoritaWire.unitRight_tensor, hH, MonoidalCategory.whiskerLeft_id]
  exact unitary_mul (presentCutRight_unitary R hV hp P ((M ⊗ A) ⊗ H) pP ι iso range hZ)
    (padMatR_unitary _ (padRightMap_unitary BimCat.bimMonoidalDagger χ' hχ' M A))

/-- The right padded presentation is natural in the padded bimodule. -/
theorem padPresentR_natural (χ' : H ⊗ D ⟶ X ⊗ H) (M : BimCat (cornerRefFrobenius hV))
    {A B : BimCat (cornerRefFrobenius hV)} (f : A ⟶ B) :
    padPresentR R hV hp P pP ι χ' M B * BimCat.mat ((M ◁ (f ▷ X)) ▷ H) =
      (BimCat.mat ((M ◁ f) ▷ H) ⊗ₖ (1 : Matrix Y Y ℂ)) * padPresentR R hV hp P pP ι χ' M A := by
  rw [padPresentR, padPresentR, Matrix.mul_assoc,
    padMatR_natural _ _ _ _ (padRightMap_natural BimCat.bimMonoidalDagger χ' M f), ← Matrix.mul_assoc,
    presentCutRight_natural, Matrix.mul_assoc]

end Padded

section WordPadding

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}

/-- **The padded presentations of a probe letter in the coordinates of words** (the padding of Lemma 15.16):
letters `m`, `h`, `x` read as a pad `M` on which the position `z` acts trivially
on the left, a pad `H` on which it acts trivially on the right, and a probe with a unitary Morita
factor `χ : D ⊗ M → M ⊗ X` and a unitary mate `χ' : H ⊗ D → X ⊗ H`, `D` the cut of an opened carrier
by `z`; with pads whose whiskerings cancel. -/
def wordPadding (χ : D ⊗ read m ⟶ read m ⊗ read x)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g) :
    PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) (.letter x) where
  left_cancel := lc
  right_cancel := rc
  Xo := ⟨Y⟩
  presL A :=
    { hom := Coord.ofMat (padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h))
      inv := Coord.ofMat (padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h))ᴴ
      hom_inv_id := by ext1; exact (padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM _ _).2
      inv_hom_id := by ext1; exact (padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM _ _).1 }
  presR A :=
    { hom := Coord.ofMat (padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A))
      inv := Coord.ofMat (padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A))ᴴ
      hom_inv_id := by ext1; exact (padPresentR_unitary R hV hp P pP ι χ' hχ' iso range hH _ _).2
      inv_hom_id := by ext1; exact (padPresentR_unitary R hV hp P pP ι χ' hχ' iso range hH _ _).1 }
  presL_unitary _ := rfl
  presR_unitary _ := rfl
  presL_natural {A B} f := by
    ext1
    have nat := padPresentL_natural R hV hp P pP ι χ f.hom (read h)
    have u := (padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM (SymPlGH.Decision.Spaces.Words.real read B)
      (read h)).2
    change BimCat.mat ((read m ◁ (read x ◁ f.hom)) ▷ read h) =
      (padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read B) (read h))ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat ((read m ◁ f.hom) ▷ read h)) *
        padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)
    rw [Matrix.mul_assoc, ← nat, ← Matrix.mul_assoc, u, Matrix.one_mul]
  presR_natural {A B} f := by
    ext1
    have nat := padPresentR_natural R hV hp P pP ι χ' (read m) f.hom
    have u := (padPresentR_unitary R hV hp P pP ι χ' hχ' iso range hH (read m)
      (SymPlGH.Decision.Spaces.Words.real read B)).2
    change BimCat.mat ((read m ◁ (f.hom ▷ read x)) ▷ read h) =
      (padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read B))ᴴ *
          (BimCat.mat ((read m ◁ f.hom) ▷ read h) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A)
    rw [Matrix.mul_assoc, ← nat, ← Matrix.mul_assoc, u, Matrix.one_mul]

end WordPadding

section ChainPadding

open ReadWords Detectors

variable (pP : CPass R V P)
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}

/-- **The padding at a shore** (the padding of Lemma 15.16: `M := pW`, `H := Wᵛp`, and `pP = p𝒜` is free on the left
with the presentation `pK ⊗ D_L` and on the right with `D_L ⊗ pK` through the old passage;
Lemmas 15.16 and 15.17): the descended probe `P` of the shore `s` of shores on one wire, whose
corner `D` is the cut of an opened
carrier by the position `p` of the seed, in the coordinates of the words of the shores, with the pads `M`, `Mᵛ`; the
left presentation through `χ`, the right one through its mate along the evaluation of `E = M Mᵛ`. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.chainPadding {τ : Type}
    (Sh : Shores act' τ) (s : τ) (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
    (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
    (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual) :
    PaddingPresentations (BimCat.wordCoordReading Sh.read) (.letter (.M s)) (.letter (.Md s)) (.letter (.P s)) :=
  wordPadding R hV hp P pP ι (read := Sh.read) (m := .M s) (h := .Md s) (x := .P s)
    (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (evMate (Sh.sh s).S.X.chiL)
    (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.liftEA s).whiskerLeft_injective (Sh.liftEA_evNorm s) e)
    (fun e => (Sh.liftEA s).whiskerRight_md_injective (Sh.liftEA_evNorm s) e)

variable (I : SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) act') (s : Bool)

/-- **The padding at a shore of the support pair**: the padding at the shore `s` of the two shores of the inputs. -/
abbrev chainPadding (ι : (shoreAt I s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
    (range : BimCat.adj ι ≫ ι = unitLeft (shoreAt I s).S.G.p (FO R hV hp P pP))
    (pF : UnitCommutes (shoreAt I s).S.G.p (FO R hV hp P pP)) (hsd : (shoreAt I s).S.A.SnakeDual) :
    PaddingPresentations (BimCat.wordCoordReading (r195Read I)) (.letter (.M s)) (.letter (.Md s))
      (.letter (.P s)) :=
  I.toShores.chainPadding R hV hp P pP s ι iso range pF hsd

end ChainPadding

end SymPlGH.Evaluation.Odd.Fine
