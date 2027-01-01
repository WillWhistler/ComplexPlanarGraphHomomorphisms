module

public import SymPlGH.Evaluation.Odd.Fine.PresentedPowers
public import SymPlGH.Evaluation.Odd.Fine.PairCut

/-!
# Presented letters of carriers and their readings (Lemma 15.16)

Lemma 15.16 (on a tensor product the left changes are applied from left to right, so that
the presentations iterate), Section 15.

For letters presented through maps into openings of carriers (`presentCut` with any map `ψ : E → F(P)`):

* `presentCut_mix`: the presentation of two such letters, read through the associator, is that of the tensor carrier
  through `(ψ₁ ⊗ ψ₂)` and the comparison `F(P₁) ⊗ F(P₂) ≅ F(P₁ ⊗ P₂)`;
* `presentMix_unit`: the presentation of a presented letter and the unit letter is its presentation after the right
  unitor, reindexed by `Y × 1 ≅ Y`;
* `presentMix_reindex_left`, `presentMix_reindex_right`, `readsMix_reindex_left`: reindexing the coordinates of a
  letter;
* `readsMix_of_carrier`: **two such letters read a map `g` of the letters as the carrier map `T` it induces on the
  openings**;
* `readsMix_presPow_two`: the presentations of the square of a probe presented by its cut read a map `g` as the
  reindexed carrier map, from the identity of `g` with a carrier map on the openings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

section Carriers

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) (pP₁ : CPass R V P₁) (pP₂ : CPass R V P₂)
  (pP₁₂ : CPass R V (P₁.tensor P₂))
  {E₁ E₂ : BimCat (cornerRefFrobenius hV)} (ψ₁ : E₁ ⟶ FO R hV hp P₁ pP₁) (ψ₂ : E₂ ⟶ FO R hV hp P₂ pP₂)

/-- **The presentation of two letters presented through openings of carriers is that of the tensor carrier**, read
through the associator. -/
theorem presentCut_mix (Z : BimCat (cornerRefFrobenius hV)) :
    presentMix R hV (fun Z => presentCut R hV hp P₁ Z pP₁ ψ₁) (fun Z => presentCut R hV hp P₂ Z pP₂ ψ₂) Z *
        balAssocMat R hV E₁ E₂ Z =
      presentCut R hV hp (P₁.tensor P₂) Z pP₁₂ ((ψ₁ ⊗ₘ ψ₂) ≫ (carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom) := by
  have coh : (α_ E₁ E₂ Z).hom ≫ psiMapMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ψ₁ ψ₂ Z =
      ((ψ₁ ⊗ₘ ψ₂) ≫ (carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom) ▷ Z := by
    have c₀ : (α_ E₁ E₂ Z).hom ≫ (ψ₁ ▷ (E₂ ⊗ Z)) ≫ (FO R hV hp P₁ pP₁ ◁ (ψ₂ ▷ Z)) ≫
        (α_ (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) Z).inv = (ψ₁ ⊗ₘ ψ₂) ▷ Z := by
      rw [MonoidalCategory.tensorHom_def]; monoidal
    simp only [psiMapMix, comp_whiskerRight, ← c₀, Category.assoc]
  have e := congrArg BimCat.mat coh
  rw [BimCat.mat_comp] at e
  rw [← presentCutMix_eq_presentMix, presentCutMix_eq R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ψ₁ ψ₂ Z, Matrix.mul_assoc]
  exact congrArg (fun A => presentLeft R hV hp (P₁.tensor P₂) Z pP₁₂ * A) e

/-- **Two letters presented through openings of carriers read a map `g` as the carrier map `T`** it induces on the
openings. -/
theorem readsMix_of_carrier (pP₂₁ : CPass R V (P₂.tensor P₁)) {T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ}
    (hT : CodeFamily.Carrier.Hom (P₁.tensor P₂) (P₂.tensor P₁) T) {g : E₁ ⊗ E₂ ⟶ E₂ ⊗ E₁}
    (hg : g ≫ (ψ₂ ⊗ₘ ψ₁) ≫ (carrierTensorIso R P₂ P₁ hV hp pP₂ pP₁ pP₂₁).hom =
      (ψ₁ ⊗ₘ ψ₂) ≫ (carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom ≫ carrierHom R hV hp hT pP₁₂ pP₂₁) :
    ReadsMix R hV (fun Z => presentCut R hV hp P₁ Z pP₁ ψ₁) (fun Z => presentCut R hV hp P₂ Z pP₂ ψ₂) g T :=
  (readsCutMix_iff_readsMix R hV hp P₁ P₂ pP₁ pP₂ ψ₁ ψ₂ g T).mp
    (readsCutMix_of_carrier R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ψ₁ ψ₂ pP₂₁ hT hg)

end Carriers

section Reindex

/-- The associator of the coordinates absorbs a unit factor. -/
theorem permAssoc_punit (Y Z : Type) [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :
    Coord.permMatrix (Equiv.prodAssoc Y PUnit Z).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ Coord.permMatrix (Equiv.punitProd Z).symm) =
      Coord.permMatrix (Equiv.prodPUnit Y).symm ⊗ₖ (1 : Matrix Z Z ℂ) := by
  rw [Coord.one_kronecker_permMatrix, Coord.permMatrix_mul_permMatrix, Coord.permMatrix_kronecker_one]
  congr 1

/-- The associator of the coordinates commutes with a reindexing of the second factor. -/
theorem permAssoc_reindex_right {Ya Yb Yb' Z : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype Yb'] [DecidableEq Yb'] [Fintype Z] [DecidableEq Z] (e : Yb ≃ Yb') :
    Coord.permMatrix (Equiv.prodAssoc Ya Yb' Z).symm *
        ((1 : Matrix Ya Ya ℂ) ⊗ₖ (Coord.permMatrix e ⊗ₖ (1 : Matrix Z Z ℂ))) =
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Ya) e) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc Ya Yb Z).symm := by
  rw [Coord.permMatrix_kronecker_one, Coord.one_kronecker_permMatrix, Coord.permMatrix_kronecker_one,
    Coord.permMatrix_mul_permMatrix, Coord.permMatrix_mul_permMatrix]
  congr 1

/-- The associator of the coordinates commutes with a reindexing of the first factor. -/
theorem permAssoc_reindex_left {Ya Ya' Yb Z : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Ya'] [DecidableEq Ya']
    [Fintype Yb] [DecidableEq Yb] [Fintype Z] [DecidableEq Z] (e : Ya ≃ Ya') :
    Coord.permMatrix (Equiv.prodAssoc Ya' Yb Z).symm * (Coord.permMatrix e ⊗ₖ (1 : Matrix (Yb × Z) (Yb × Z) ℂ)) =
      (Coord.permMatrix (Equiv.prodCongr e (Equiv.refl Yb)) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc Ya Yb Z).symm := by
  rw [Coord.permMatrix_kronecker_one, Coord.permMatrix_kronecker_one, Coord.permMatrix_mul_permMatrix,
    Coord.permMatrix_mul_permMatrix]
  congr 1

end Reindex

section MixReindex

variable {E₁ E₂ : BimCat (cornerRefFrobenius hV)} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]
  (pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ)
  (pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yb × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ)

/-- **Reindexing the coordinates of the second letter reindexes the presentation of the two letters.** -/
theorem presentMix_reindex_right {Yb' : Type} [Fintype Yb'] [DecidableEq Yb'] (e : Yb ≃ Yb')
    (Z : BimCat (cornerRefFrobenius hV)) :
    presentMix R hV pres₁ (fun Z => (Coord.permMatrix e ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * pres₂ Z) Z =
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Ya) e) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        presentMix R hV pres₁ pres₂ Z := by
  unfold presentMix
  rw [show (1 : Matrix Ya Ya ℂ) ⊗ₖ ((Coord.permMatrix e ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * pres₂ Z) =
      ((1 : Matrix Ya Ya ℂ) ⊗ₖ (Coord.permMatrix e ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))) *
        ((1 : Matrix Ya Ya ℂ) ⊗ₖ pres₂ Z) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc Ya Yb' Z.bim.ι).symm), permAssoc_reindex_right]
  simp only [Matrix.mul_assoc]

/-- **Reindexing the coordinates of the first letter reindexes the presentation of the two letters.** -/
theorem presentMix_reindex_left {Ya' : Type} [Fintype Ya'] [DecidableEq Ya'] (e : Ya ≃ Ya')
    (Z : BimCat (cornerRefFrobenius hV)) :
    presentMix R hV (fun Z => (Coord.permMatrix e ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * pres₁ Z) pres₂ Z =
      (Coord.permMatrix (Equiv.prodCongr e (Equiv.refl Yb)) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        presentMix R hV pres₁ pres₂ Z := by
  have c : ((1 : Matrix Ya' Ya' ℂ) ⊗ₖ pres₂ Z) *
      (Coord.permMatrix e ⊗ₖ (1 : Matrix (Fin (BimCat.bc E₂ Z).d) (Fin (BimCat.bc E₂ Z).d) ℂ)) =
      (Coord.permMatrix e ⊗ₖ (1 : Matrix (Yb × Z.bim.ι) (Yb × Z.bim.ι) ℂ)) * ((1 : Matrix Ya Ya ℂ) ⊗ₖ pres₂ Z) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold presentMix
  change _ * _ * ((Coord.permMatrix e ⊗ₖ (1 : Matrix (Fin (BimCat.bc E₂ Z).d) (Fin (BimCat.bc E₂ Z).d) ℂ)) *
    cutRowsFin R hV (pres₁ (E₂ ⊗ Z))) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc Ya' Yb Z.bim.ι).symm), c,
    ← Matrix.mul_assoc, permAssoc_reindex_left]
  simp only [Matrix.mul_assoc]

/-- **Reindexing the coordinates of the first letter reindexes its readings.** -/
theorem readsMix_reindex_left {Ya' : Type} [Fintype Ya'] [DecidableEq Ya'] (e : Ya ≃ Ya')
    {g : E₁ ⊗ E₂ ⟶ E₂ ⊗ E₁} {T : Matrix (Yb × Ya) (Ya × Yb) ℂ} (hT : ReadsMix R hV pres₁ pres₂ g T) :
    ReadsMix R hV (fun Z => (Coord.permMatrix e ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * pres₁ Z) pres₂ g
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yb) e) * T *
        Coord.permMatrix (Equiv.prodCongr e (Equiv.refl Yb)).symm) := by
  intro W
  rw [presentMix_reindex_right, presentMix_reindex_left, Matrix.mul_assoc, hT W, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yb) e) * T), Coord.permMatrix_symm_mul,
    Matrix.mul_one]

/-- **The presentation of a presented letter and the unit letter is its presentation after the right unitor**,
reindexed by `Y × 1 ≅ Y`. -/
theorem presentMix_unit (nat₁ : NaturalPres R hV pres₁) (Z : BimCat (cornerRefFrobenius hV)) :
    presentMix R hV pres₁ (presUnit R hV) Z * balAssocMat R hV E₁ (𝟙_ (BimCat (cornerRefFrobenius hV))) Z =
      (Coord.permMatrix (Equiv.prodPUnit Ya).symm ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        (pres₁ Z * BimCat.tmat (N := Z) (N' := Z) (BimCat.mat (ρ_ E₁).hom) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) := by
  have hn : ((1 : Matrix Ya Ya ℂ) ⊗ₖ balUnitMat R hV Z) *
      cutRowsFin R hV (pres₁ (𝟙_ (BimCat (cornerRefFrobenius hV)) ⊗ Z)) =
      pres₁ Z * BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (λ_ Z).hom) :=
    (nat₁ _ _ (λ_ Z).hom).symm
  have tri : BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat (λ_ Z).hom) *
      balAssocMat R hV E₁ (𝟙_ (BimCat (cornerRefFrobenius hV))) Z =
      BimCat.tmat (N := Z) (N' := Z) (BimCat.mat (ρ_ E₁).hom) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) := by
    have e := congrArg BimCat.mat (MonoidalCategory.triangle E₁ Z)
    rw [BimCat.mat_comp, BimCat.mat_whiskerLeft'] at e
    exact e
  have split : (1 : Matrix Ya Ya ℂ) ⊗ₖ presUnit R hV Z =
      ((1 : Matrix Ya Ya ℂ) ⊗ₖ Coord.permMatrix (Equiv.punitProd Z.bim.ι).symm) *
        ((1 : Matrix Ya Ya ℂ) ⊗ₖ balUnitMat R hV Z) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; rfl
  unfold presentMix
  rw [split, ← Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc Ya PUnit Z.bim.ι).symm), permAssoc_punit]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Ya Ya ℂ) ⊗ₖ balUnitMat R hV Z), hn, Matrix.mul_assoc, tri]

end MixReindex

/-- The presentation of a cut through a composite map is that of the second map after the first. -/
theorem presentCut_comp {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
    {E E' : BimCat (cornerRefFrobenius hV)} (f : E ⟶ E') (ψ : E' ⟶ FO R hV hp P pP)
    (Z : BimCat (cornerRefFrobenius hV)) :
    presentCut R hV hp P Z pP (f ≫ ψ) =
      presentCut R hV hp P Z pP ψ * BimCat.tmat (N := Z) (N' := Z) (BimCat.mat f) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) := by
  have e := (congrArg BimCat.mat (MonoidalCategory.comp_whiskerRight f ψ (Z := Z))).trans
    (BimCat.mat_comp (f ▷ Z) (ψ ▷ Z))
  unfold presentCut
  rw [Matrix.mul_assoc]
  exact congrArg (fun A => presentLeft R hV hp P Z pP * A) e

section Square

open ReadWords Detectors

variable {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h : L}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) act}
  (s : D.ProbeSide) (Pr : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) s.probe.obj)
  {E : BimCat (cornerRefFrobenius hV)} (P : F.Carrier Pr.Xo.ι) (pP : CPass R V P)
  (ψ : E ⟶ FO R hV hp P pP) (pPP : CPass R V (P.tensor P))

/-- **The cut map of the square of a presented letter**: `ψ ⊗ (ρ ψ)` followed by the comparison
`F(P) ⊗ F(P) ≅ F(P ⊗ P)`. -/
abbrev squareCut :
    E ⊗ (E ⊗
      𝟙_ (BimCat (cornerRefFrobenius hV))) ⟶ FO R hV hp (P.tensor P) pPP :=
  (ψ ⊗ₘ ((ρ_ (E)).hom ≫ ψ)) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom

/-- **The presentations of the square of a letter presented through a carrier are those of the square carrier**,
through `squareCut` and the reindexing `Y × Y ≅ Y × (Y × 1)`. -/
theorem presPow_two_eq
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV),
      Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc (E) Z).d) ℂ}
    (hpres : ∀ Z, pres Z = presentCut R hV hp P Z pP ψ) (nat : NaturalPres R hV pres) :
    presPow R hV s Pr pres 2 = fun Z =>
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Pr.Xo.ι) (Equiv.prodPUnit Pr.Xo.ι).symm) ⊗ₖ
        (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        presentCut R hV hp (P.tensor P) Z pPP (squareCut R hV hp s Pr P pP ψ pPP) := by
  obtain rfl : pres = fun Z => presentCut R hV hp P Z pP ψ := funext hpres
  have h1 : presPow R hV s Pr (fun Z => presentCut R hV hp P Z pP ψ) 1 = fun Z =>
      (Coord.permMatrix (Equiv.prodPUnit Pr.Xo.ι).symm ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        presentCut R hV hp P Z pP ((ρ_ (E)).hom ≫ ψ) := by
    funext Z
    exact (presentMix_unit R hV _ nat Z).trans (by rw [presentCut_comp])
  funext Z
  show presentMix R hV (fun Z => presentCut R hV hp P Z pP ψ)
      (presPow R hV s Pr (fun Z => presentCut R hV hp P Z pP ψ) 1) Z *
      balAssocMat R hV (E)
        (padPow (C := BimCat (cornerRefFrobenius hV)) E 1) Z = _
  rw [h1]
  refine (congrArg (fun A => A * balAssocMat R hV (E)
      (E ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) Z)
    (presentMix_reindex_right R hV (fun Z => presentCut R hV hp P Z pP ψ)
      (fun Z => presentCut R hV hp P Z pP ((ρ_ (E)).hom ≫ ψ))
      (Equiv.prodPUnit Pr.Xo.ι).symm Z)).trans ?_
  exact (Matrix.mul_assoc _ _ _).trans (congrArg (fun A => (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Pr.Xo.ι)
    (Equiv.prodPUnit Pr.Xo.ι).symm) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * A)
    (presentCut_mix R hV hp P P pP pP pPP ψ ((ρ_ (E)).hom ≫ ψ) Z))

/-- **The presentations of the square of a probe presented by its cut and of a second presented letter read a map `g`
as the reindexed carrier map `T`** when `g` is carried by the cut maps and the comparisons to the opening of `T`. -/
theorem readsMix_presPow_two
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV),
      Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc (E) Z).d) ℂ}
    (hpres : ∀ Z, pres Z = presentCut R hV hp P Z pP ψ) (nat : NaturalPres R hV pres)
    {Yc : Type} [Fintype Yc] [DecidableEq Yc] (Pc : F.Carrier Yc) (pPc : CPass R V Pc)
    {Ec : BimCat (cornerRefFrobenius hV)} (ψc : Ec ⟶ FO R hV hp Pc pPc)
    {q : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yc × Z.bim.ι) (Fin (BimCat.bc Ec Z).d) ℂ}
    (hq : ∀ Z, q Z = presentCut R hV hp Pc Z pPc ψc)
    (pPPc : CPass R V ((P.tensor P).tensor Pc)) (pPcPP : CPass R V (Pc.tensor (P.tensor P)))
    {T : Matrix (Yc × (Pr.Xo.ι × Pr.Xo.ι)) ((Pr.Xo.ι × Pr.Xo.ι) × Yc) ℂ}
    (hT : CodeFamily.Carrier.Hom ((P.tensor P).tensor Pc) (Pc.tensor (P.tensor P)) T)
    {g : padPow (C := BimCat (cornerRefFrobenius hV)) E 2 ⊗ Ec ⟶
      Ec ⊗ padPow (C := BimCat (cornerRefFrobenius hV)) E 2}
    (hg : g ≫ (ψc ⊗ₘ squareCut R hV hp s Pr P pP ψ pPP) ≫
        (carrierTensorIso R Pc (P.tensor P) hV hp pPc pPP pPcPP).hom =
      (squareCut R hV hp s Pr P pP ψ pPP ⊗ₘ ψc) ≫ (carrierTensorIso R (P.tensor P) Pc hV hp pPP pPc pPPc).hom ≫
        carrierHom R hV hp hT pPPc pPcPP) :
    ReadsMix R hV (presPow R hV s Pr pres 2) q g
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yc)
          (Equiv.prodCongr (Equiv.refl Pr.Xo.ι) (Equiv.prodPUnit Pr.Xo.ι).symm)) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Pr.Xo.ι) (Equiv.prodPUnit Pr.Xo.ι).symm)
          (Equiv.refl Yc)).symm) := by
  obtain rfl : q = fun Z => presentCut R hV hp Pc Z pPc ψc := funext hq
  rw [presPow_two_eq R hV hp s Pr P pP ψ pPP hpres nat]
  exact readsMix_reindex_left R hV _ _ (Equiv.prodCongr (Equiv.refl Pr.Xo.ι) (Equiv.prodPUnit Pr.Xo.ι).symm)
    (readsMix_of_carrier R hV hp (P.tensor P) Pc pPP pPc pPPc (squareCut R hV hp s Pr P pP ψ pPP) ψc pPcPP hT hg)

/-- **The presentations of the first power of a letter presented through a carrier** are those of the carrier through
the right unitor and `ψ`, reindexed by `Y ≅ Y × 1`. -/
theorem presPow_one_eq
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ}
    (hpres : ∀ Z, pres Z = presentCut R hV hp P Z pP ψ) (nat : NaturalPres R hV pres) :
    presPow R hV s Pr pres 1 = fun Z =>
      (Coord.permMatrix (Equiv.prodPUnit Pr.Xo.ι).symm ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) *
        presentCut R hV hp P Z pP ((ρ_ E).hom ≫ ψ) := by
  obtain rfl : pres = fun Z => presentCut R hV hp P Z pP ψ := funext hpres
  funext Z
  exact (presentMix_unit R hV _ nat Z).trans (by rw [presentCut_comp])

/-- **The presentations of the first power of a probe presented by its cut and of a second presented letter read a
map `g` as the reindexed carrier map `T`** when `g` is carried by the cut maps and the comparisons to the opening of
`T`. -/
theorem readsMix_presPow_one
    {pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ}
    (hpres : ∀ Z, pres Z = presentCut R hV hp P Z pP ψ) (nat : NaturalPres R hV pres)
    {Yc : Type} [Fintype Yc] [DecidableEq Yc] (Pc : F.Carrier Yc) (pPc : CPass R V Pc)
    {Ec : BimCat (cornerRefFrobenius hV)} (ψc : Ec ⟶ FO R hV hp Pc pPc)
    {q : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yc × Z.bim.ι) (Fin (BimCat.bc Ec Z).d) ℂ}
    (hq : ∀ Z, q Z = presentCut R hV hp Pc Z pPc ψc)
    (pPPc : CPass R V (P.tensor Pc)) (pPcP : CPass R V (Pc.tensor P))
    {T : Matrix (Yc × Pr.Xo.ι) (Pr.Xo.ι × Yc) ℂ} (hT : CodeFamily.Carrier.Hom (P.tensor Pc) (Pc.tensor P) T)
    {g : padPow (C := BimCat (cornerRefFrobenius hV)) E 1 ⊗ Ec ⟶ Ec ⊗ padPow (C := BimCat (cornerRefFrobenius hV)) E 1}
    (hg : g ≫ (ψc ⊗ₘ ((ρ_ E).hom ≫ ψ)) ≫ (carrierTensorIso R Pc P hV hp pPc pP pPcP).hom =
      (((ρ_ E).hom ≫ ψ) ⊗ₘ ψc) ≫ (carrierTensorIso R P Pc hV hp pP pPc pPPc).hom ≫
        carrierHom R hV hp hT pPPc pPcP) :
    ReadsMix R hV (presPow R hV s Pr pres 1) q g
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yc) (Equiv.prodPUnit Pr.Xo.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit Pr.Xo.ι).symm (Equiv.refl Yc)).symm) := by
  obtain rfl : q = fun Z => presentCut R hV hp Pc Z pPc ψc := funext hq
  rw [presPow_one_eq R hV hp s Pr P pP ψ hpres nat]
  exact readsMix_reindex_left R hV _ _ (Equiv.prodPUnit Pr.Xo.ι).symm
    (readsMix_of_carrier R hV hp P Pc pP pPc pPPc ((ρ_ E).hom ≫ ψ) ψc pPcP hT hg)

end Square

end SymPlGH.Evaluation.Odd.Fine
