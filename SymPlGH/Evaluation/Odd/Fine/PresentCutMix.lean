module

public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Detectors.PaddingReads
public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-fold free presentations of the cuts of two letters (Lemma 15.16)

Lemma 15.16 (the free presentations `pK ⊗ D_L` of the cut probes, applied
to each letter of a word, the left changes on a tensor product being applied from left to right), with the two letters
of a word in two different probes, as at the matching cut of a cell (Section 15).

For two carriers `P₁`, `P₂`, cuts `D₁ ↪ F(P₁)`, `D₂ ↪ F(P₂)` by positions and two probes with Morita factors
`χ₁ : D₁ ⊗ M → M ⊗ X₁`, `χ₂ : D₂ ⊗ M → M ⊗ X₂` over common pads:

* `presentCutMix Z`: the presentation of `D₁ ⊗_K (D₂ ⊗_K Z)` by `(Y₁ × Y₂) × Z`, the free presentations of the two
  cuts applied one after the other (`presentCutMix_unitary`);
* `ReadsCutMix g T`: the presentations read a map `g : D₁ ⊗ D₂ → D₂ ⊗ D₁` of the two letters as a matrix
  `T : (Y₁ × Y₂) → (Y₂ × Y₁)`;
* `Chains.padLeftMapMix χ₁ χ₂`: the left padding change of the two letters, in any monoidal dagger category;
  `padPresentL_mix`: the padded presentations of the two letters, composed, are the presentation of the two cuts
  after the padding change, and `padPresentL_mix_reads`: they read a map `φ : X₁ ⊗ X₂ → X₂ ⊗ X₁` as `T` when the
  padding changes carry `φ` to a map `g` read as `T`;
* `wordPadding_mix_presL`, `wordPadding_mix_readsL`: **in the coordinates of words, the padded presentations of
  `X₁ ⊗ X₂` and `X₂ ⊗ X₁` read `φ` as `T`.**

With one carrier, one cut and one Morita factor these are the two-fold presentations of PresentCutTwo.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section PadMapsMix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {D₁ D₂ M X₁ X₂ : C}

/-- **The left padding change of two letters of two probes**
`(M ⊗ ((X₁ ⊗ X₂) ⊗ W)) ⊗ H → D₁ ⊗ (D₂ ⊗ ((M ⊗ W) ⊗ H))` through passages `χ₁ : D₁ ⊗ M → M ⊗ X₁` and
`χ₂ : D₂ ⊗ M → M ⊗ X₂`: the change of the first letter, then of the second. -/
def padLeftMapMix (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂) (W H : C) :
    (M ⊗ ((X₁ ⊗ X₂) ⊗ W)) ⊗ H ⟶ D₁ ⊗ (D₂ ⊗ ((M ⊗ W) ⊗ H)) :=
  ((M ◁ (α_ X₁ X₂ W).hom) ▷ H) ≫ padLeftMap d χ₁ (X₂ ⊗ W) H ≫ (D₁ ◁ padLeftMap d χ₂ W H)

end PadMapsMix

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂)

/-- A matrix with rows `Y × (D ⊗ W)`, read with the coordinates `Y × Fin` of the balanced product. -/
def cutRowsFin {D W : BimCat (cornerRefFrobenius hV)} {Y X : Type} (N : Matrix (Y × (D ⊗ W).bim.ι) X ℂ) :
    Matrix (Y × Fin (BimCat.bc D W).d) X ℂ :=
  N

/-- The matrix of a map `D₁ ⊗ (D₂ ⊗ W) → D₂ ⊗ (D₁ ⊗ W)` in the coordinates of the balanced products. -/
def matCutMix {D₁ D₂ W : BimCat (cornerRefFrobenius hV)} (f : D₁ ⊗ (D₂ ⊗ W) ⟶ D₂ ⊗ (D₁ ⊗ W)) :
    Matrix (Fin (BimCat.bc D₂ (D₁ ⊗ W)).d) (Fin (BimCat.bc D₁ (D₂ ⊗ W)).d) ℂ :=
  BimCat.mat f

section Mix

variable {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (pP₁ : CPass R V P₁) (pP₂ : CPass R V P₂)
  (ι₁ : D₁ ⟶ FO R hV hp P₁ pP₁) (ι₂ : D₂ ⟶ FO R hV hp P₂ pP₂)
  {z₁ z₂ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The free presentations of the cuts of two letters**: `D₁ ⊗_K (D₂ ⊗_K Z) ≅ (Y₁ × Y₂) × Z`, the presentation of
`D₂ ⊗ Z` after that of `D₁ ⊗ (D₂ ⊗ Z)`. -/
def presentCutMix (Z : BimCat (cornerRefFrobenius hV)) :
    Matrix ((Y₁ × Y₂) × Z.bim.ι) (Fin (BimCat.bc D₁ (D₂ ⊗ Z)).d) ℂ :=
  Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ Z.bim.ι).symm *
    ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentCut R hV hp P₂ Z pP₂ ι₂) *
    cutRowsFin R hV (presentCut R hV hp P₁ (D₂ ⊗ Z) pP₁ ι₁)

/-- **The presentations of the cuts read a map `g : D₁ ⊗ D₂ → D₂ ⊗ D₁` of the two letters as `T`** on every
padded object. -/
def ReadsCutMix (g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁) (T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ) : Prop :=
  ∀ W : BimCat (cornerRefFrobenius hV), presentCutMix R hV hp P₂ P₁ pP₂ pP₁ ι₂ ι₁ W *
    matCutMix R hV ((α_ D₁ D₂ W).inv ≫ (g ▷ W) ≫ (α_ D₂ D₁ W).hom) =
      (T ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ W

section MixPad

variable {M X₁ X₂ : BimCat (cornerRefFrobenius hV)}

/-- **The left presentations of two letters of two probes compose to the presentation of the two cuts after the
padding change.** -/
theorem padPresentL_mix (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂) (W H : BimCat (cornerRefFrobenius hV)) :
    Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ ((M ⊗ W) ⊗ H).bim.ι).symm *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ padPresentL R hV hp P₂ pP₂ ι₂ χ₂ W H) *
        padPresentL R hV hp P₁ pP₁ ι₁ χ₁ (X₂ ⊗ W) H * BimCat.mat ((M ◁ (α_ X₁ X₂ W).hom) ▷ H) =
      presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ ((M ⊗ W) ⊗ H) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) := by
  have nat := presentCut_natural R hV hp P₁ ((M ⊗ (X₂ ⊗ W)) ⊗ H) pP₁ ι₁
    (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)
  have k : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) *
      presentCut R hV hp P₁ ((M ⊗ (X₂ ⊗ W)) ⊗ H) pP₁ ι₁ =
      cutRowsFin R hV (presentCut R hV hp P₁ (D₂ ⊗ ((M ⊗ W) ⊗ H)) pP₁ ι₁) *
        BimCat.tmat (M := D₁) (M' := D₁) (1 : Matrix D₁.bim.ι D₁.bim.ι ℂ)
          (BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) := nat.symm
  have m : BimCat.tmat (M := D₁) (M' := D₁) (1 : Matrix D₁.bim.ι D₁.bim.ι ℂ)
        (BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) *
      (padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ (X₂ ⊗ W) H) *
        BimCat.mat ((M ◁ (α_ X₁ X₂ W).hom) ▷ H)) =
      padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) := by
    have e := congrArg BimCat.mat (padLeftMapMix.eq_1 BimCat.bimMonoidalDagger χ₁ χ₂ W H)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at e
    exact (Matrix.mul_assoc _ _ _).symm.trans e.symm
  have kr : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (presentCut R hV hp P₂ ((M ⊗ W) ⊗ H) pP₂ ι₂ *
      padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H))) =
      ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentCut R hV hp P₂ ((M ⊗ W) ⊗ H) pP₂ ι₂) *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ ((M ⊗ W) ⊗ H).bim.ι).symm *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (presentCut R hV hp P₂ ((M ⊗ W) ⊗ H) pP₂ ι₂ *
          padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H))) *
        (presentCut R hV hp P₁ ((M ⊗ (X₂ ⊗ W)) ⊗ H) pP₁ ι₁ *
          padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ (X₂ ⊗ W) H)) *
        BimCat.mat ((M ◁ (α_ X₁ X₂ W).hom) ▷ H) =
      Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ ((M ⊗ W) ⊗ H).bim.ι).symm *
          ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentCut R hV hp P₂ ((M ⊗ W) ⊗ H) pP₂ ι₂) *
          cutRowsFin R hV (presentCut R hV hp P₁ (D₂ ⊗ ((M ⊗ W) ⊗ H)) pP₁ ι₁) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H)
  rw [kr, ← m]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)), k]
  simp only [Matrix.mul_assoc]

/-- **The left presentations of two letters of two probes read `φ : X₁ ⊗ X₂ → X₂ ⊗ X₁` as `T`** when the padding
changes carry `φ` to a map `g` of the two cut letters read as `T` by the presentations of the cuts. -/
theorem padPresentL_mix_reads (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂) {φ : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁}
    {g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁} {T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ}
    (hT : ReadsCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ g T) (W H : BimCat (cornerRefFrobenius hV))
    (hφ : ((M ◁ (φ ▷ W)) ▷ H) ≫ padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H =
      padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H ≫ (α_ D₁ D₂ ((M ⊗ W) ⊗ H)).inv ≫
        (g ▷ ((M ⊗ W) ⊗ H)) ≫ (α_ D₂ D₁ ((M ⊗ W) ⊗ H)).hom) :
    presentCutMix R hV hp P₂ P₁ pP₂ pP₁ ι₂ ι₁ ((M ⊗ W) ⊗ H) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H) * BimCat.mat ((M ◁ (φ ▷ W)) ▷ H) =
      (T ⊗ₖ (1 : Matrix ((M ⊗ W) ⊗ H).bim.ι ((M ⊗ W) ⊗ H).bim.ι ℂ)) *
        (presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ ((M ⊗ W) ⊗ H) *
          padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H)) := by
  have m : padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H) * BimCat.mat ((M ◁ (φ ▷ W)) ▷ H) =
      matCutMix R hV ((α_ D₁ D₂ ((M ⊗ W) ⊗ H)).inv ≫ (g ▷ ((M ⊗ W) ⊗ H)) ≫ (α_ D₂ D₁ ((M ⊗ W) ⊗ H)).hom) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) :=
    (BimCat.mat_comp _ _).symm.trans ((congrArg BimCat.mat hφ).trans (BimCat.mat_comp _ _))
  rw [Matrix.mul_assoc, m, ← Matrix.mul_assoc (presentCutMix R hV hp P₂ P₁ pP₂ pP₁ ι₂ ι₁ ((M ⊗ W) ⊗ H)), hT,
    Matrix.mul_assoc]

end MixPad

end Mix

section WordMix

open ReadWords Detectors

variable {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (pP₁ : CPass R V P₁) (pP₂ : CPass R V P₂)
  (ι₁ : D₁ ⟶ FO R hV hp P₁ pP₁) (ι₂ : D₂ ⟶ FO R hV hp P₂ pP₂)
  {z₁ z₂ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x₁ x₂ : L}
  (χ₁ : D₁ ⊗ read m ⟶ read m ⊗ read x₁) (hχ₁ : χ₁ ≫ BimCat.adj χ₁ = 𝟙 _ ∧ BimCat.adj χ₁ ≫ χ₁ = 𝟙 _)
  (χ'₁ : read h ⊗ D₁ ⟶ read x₁ ⊗ read h) (hχ'₁ : χ'₁ ≫ BimCat.adj χ'₁ = 𝟙 _ ∧ BimCat.adj χ'₁ ≫ χ'₁ = 𝟙 _)
  (χ₂ : D₂ ⊗ read m ⟶ read m ⊗ read x₂) (hχ₂ : χ₂ ≫ BimCat.adj χ₂ = 𝟙 _ ∧ BimCat.adj χ₂ ≫ χ₂ = 𝟙 _)
  (χ'₂ : read h ⊗ D₂ ⟶ read x₂ ⊗ read h) (hχ'₂ : χ'₂ ≫ BimCat.adj χ'₂ = 𝟙 _ ∧ BimCat.adj χ'₂ ≫ χ'₂ = 𝟙 _)
  (iso₁ : ι₁ ≫ BimCat.adj ι₁ = 𝟙 D₁) (range₁ : BimCat.adj ι₁ ≫ ι₁ = unitLeft z₁ (FO R hV hp P₁ pP₁))
  (pF₁ : UnitCommutes z₁ (FO R hV hp P₁ pP₁)) (iso₂ : ι₂ ≫ BimCat.adj ι₂ = 𝟙 D₂)
  (range₂ : BimCat.adj ι₂ ≫ ι₂ = unitLeft z₂ (FO R hV hp P₂ pP₂)) (pF₂ : UnitCommutes z₂ (FO R hV hp P₂ pP₂))
  (hM₁ : unitLeft z₁ (read m) = 𝟙 _) (hH₁ : unitRight z₁ (read h) = 𝟙 _)
  (hM₂ : unitLeft z₂ (read m) = 𝟙 _) (hH₂ : unitRight z₂ (read h) = 𝟙 _)
  (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- **The left presentation of two letters of two probes in the coordinates of words** is the presentation of the
two cuts after the padding change. -/
theorem wordPadding_mix_presL (A : Words read) :
    Coord.mat ((PaddingPresentations.tensor
      (wordPadding R hV hp P₁ pP₁ ι₁ χ₁ hχ₁ χ'₁ hχ'₁ iso₁ range₁ pF₁ hM₁ hH₁ lc rc)
      (wordPadding R hV hp P₂ pP₂ ι₂ χ₂ hχ₂ χ'₂ hχ'₂ iso₂ range₂ pF₂ hM₂ hH₂ lc rc)).presL A).hom =
    presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) *
      padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ (SymPlGH.Decision.Spaces.Words.real read A) (read h)) :=
  padPresentL_mix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ χ₁ χ₂ _ _

/-- **The padded presentations of `X₁ ⊗ X₂` and `X₂ ⊗ X₁` read a map `φ : X₁ ⊗ X₂ → X₂ ⊗ X₁` as `T`** when the
padding changes carry `φ` to a map `g` of the two cut letters read as `T` by the presentations of the cuts. -/
theorem wordPadding_mix_readsL {φ : read x₁ ⊗ read x₂ ⟶ read x₂ ⊗ read x₁} {g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁}
    {T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ} (hT : ReadsCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ g T)
    (hφ : ∀ W, ((read m ◁ (φ ▷ W)) ▷ read h) ≫ padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W (read h) =
      padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W (read h) ≫ (α_ D₁ D₂ ((read m ⊗ W) ⊗ read h)).inv ≫
        (g ▷ ((read m ⊗ W) ⊗ read h)) ≫ (α_ D₂ D₁ ((read m ⊗ W) ⊗ read h)).hom) :
    PaddingPresentations.ReadsL₂
      (PaddingPresentations.tensor (wordPadding R hV hp P₁ pP₁ ι₁ χ₁ hχ₁ χ'₁ hχ'₁ iso₁ range₁ pF₁ hM₁ hH₁ lc rc)
        (wordPadding R hV hp P₂ pP₂ ι₂ χ₂ hχ₂ χ'₂ hχ'₂ iso₂ range₂ pF₂ hM₂ hH₂ lc rc))
      (PaddingPresentations.tensor (wordPadding R hV hp P₂ pP₂ ι₂ χ₂ hχ₂ χ'₂ hχ'₂ iso₂ range₂ pF₂ hM₂ hH₂ lc rc)
        (wordPadding R hV hp P₁ pP₁ ι₁ χ₁ hχ₁ χ'₁ hχ'₁ iso₁ range₁ pF₁ hM₁ hH₁ lc rc))
      (InducedCategory.homMk φ) (Coord.ofMat (X := ⟨Y₁⟩ ⊗ ⟨Y₂⟩) (Y := ⟨Y₂⟩ ⊗ ⟨Y₁⟩) T) := by
  intro A
  have hT₂ := wordPadding_mix_presL R hV hp P₂ P₁ pP₂ pP₁ ι₂ ι₁ χ₂ hχ₂ χ'₂ hχ'₂ χ₁ hχ₁ χ'₁ hχ'₁ iso₂ range₂ pF₂
    iso₁ range₁ pF₁ hM₂ hH₂ hM₁ hH₁ lc rc A
  have hT₁ := wordPadding_mix_presL R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ χ₁ hχ₁ χ'₁ hχ'₁ χ₂ hχ₂ χ'₂ hχ'₂ iso₁ range₁ pF₁
    iso₂ range₂ pF₂ hM₁ hH₁ hM₂ hH₂ lc rc A
  have rd := padPresentL_mix_reads R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ χ₁ χ₂ hT
    (SymPlGH.Decision.Spaces.Words.real read A) (read h) (hφ (SymPlGH.Decision.Spaces.Words.real read A))
  rw [← Category.assoc, Iso.eq_comp_inv]
  ext1
  rw [Coord.mat_comp, Coord.mat_comp, hT₂, hT₁]
  exact rd

end WordMix

end SymPlGH.Evaluation.Odd.Fine
