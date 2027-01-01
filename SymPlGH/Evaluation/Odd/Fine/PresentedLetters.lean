module

public import SymPlGH.Evaluation.Odd.Fine.PresentCutMix

@[expose] public section

attribute [local simp] Function.swap

/-!
# Letters presented by natural families of free presentations (Lemma 15.16)

Lemma 15.16 (the free presentations `pK ⊗ D_L` of the cut probes, applied to each
letter of a word, the left changes on a tensor product being applied from left to right, so that the
presentations iterate).

The two-fold presentations of PresentCutMix with the cuts replaced by any natural family of free presentations of a
letter (`NaturalPres`):

* `presentMix`, `presentCutMix_eq_presentMix`: the presentation of two presented letters, which for two cuts is
  `presentCutMix`;
* `ReadsMix`, `readsCutMix_iff_readsMix`: two presented letters read a map of the two letters as a matrix;
* `padPresent_mix`, `padPresent_mix_reads`: the padded presentations of two presented letters compose to their
  presentation after the padding change, and read `φ` as `T` when the padding changes carry `φ` to a map read as `T`;
* `PresentsL`, `wordPadding_presentsL`: a padded presentation of a word presented by a family and a pad factor, as
  the padded presentation of a letter of a probe is by the presentations of its cut;
* `tensor_presentsMix`, `tensor_mix_readsL`: **the tensor of two presented words is presented by the presentation of
  the two letters, and the padded presentations of `X₁ ⊗ X₂` and `X₂ ⊗ X₁` read `φ` as `T`.**
-/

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
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂)

/-! ### Letters presented by a natural family of presentations -/

section Presented

variable {E₁ E₂ : BimCat (cornerRefFrobenius hV)} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]

/-- **A natural family of free presentations** of `E ⊗_K Z` by `Ya × Z`, natural in `Z` (as the presentations of the
cuts, `presentCut_natural`). -/
def NaturalPres (pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ) :
    Prop :=
  ∀ (Z Z' : BimCat (cornerRefFrobenius hV)) (f : Z ⟶ Z'),
    pres Z' * BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ) (BimCat.mat f) =
      ((1 : Matrix Ya Ya ℂ) ⊗ₖ BimCat.mat f) * pres Z

/-- **The presentations of two presented letters**: `E₁ ⊗_K (E₂ ⊗_K Z) ≅ (Ya × Yb) × Z`, the presentation of `E₂ ⊗ Z`
after that of `E₁ ⊗ (E₂ ⊗ Z)`. -/
def presentMix (pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ)
    (pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yb × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ)
    (Z : BimCat (cornerRefFrobenius hV)) : Matrix ((Ya × Yb) × Z.bim.ι) (Fin (BimCat.bc E₁ (E₂ ⊗ Z)).d) ℂ :=
  Coord.permMatrix (Equiv.prodAssoc Ya Yb Z.bim.ι).symm * ((1 : Matrix Ya Ya ℂ) ⊗ₖ pres₂ Z) *
    cutRowsFin R hV (pres₁ (E₂ ⊗ Z))

/-- The presentations of the cuts of two letters are those of two presented letters. -/
theorem presentCutMix_eq_presentMix {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (pP₁ : CPass R V P₁)
    (pP₂ : CPass R V P₂) (ι₁ : D₁ ⟶ FO R hV hp P₁ pP₁) (ι₂ : D₂ ⟶ FO R hV hp P₂ pP₂) :
    presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ =
      presentMix R hV (fun Z => presentCut R hV hp P₁ Z pP₁ ι₁) (fun Z => presentCut R hV hp P₂ Z pP₂ ι₂) :=
  rfl

/-- **Two presented letters read a map `g : E₁ ⊗ E₂ → E₂ ⊗ E₁` as `T`** on every padded object. -/
def ReadsMix (pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ)
    (pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yb × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ)
    (g : E₁ ⊗ E₂ ⟶ E₂ ⊗ E₁) (T : Matrix (Yb × Ya) (Ya × Yb) ℂ) : Prop :=
  ∀ W : BimCat (cornerRefFrobenius hV), presentMix R hV pres₂ pres₁ W *
    matCutMix R hV ((α_ E₁ E₂ W).inv ≫ (g ▷ W) ≫ (α_ E₂ E₁ W).hom) =
      (T ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * presentMix R hV pres₁ pres₂ W

/-- A map is read by the two-fold cut presentation exactly when it is read by the mixed
    presentation. -/
theorem readsCutMix_iff_readsMix {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (pP₁ : CPass R V P₁)
    (pP₂ : CPass R V P₂) (ι₁ : D₁ ⟶ FO R hV hp P₁ pP₁) (ι₂ : D₂ ⟶ FO R hV hp P₂ pP₂) (g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁)
    (T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ) :
    ReadsCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ g T ↔
      ReadsMix R hV (fun Z => presentCut R hV hp P₁ Z pP₁ ι₁) (fun Z => presentCut R hV hp P₂ Z pP₂ ι₂) g T :=
  Iff.rfl

section PresentedPad

variable {M X₁ X₂ : BimCat (cornerRefFrobenius hV)}
  (pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Ya × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ)
  (pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Yb × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ)

/-- **The left presentations of two presented letters compose to the presentation of the two letters after the
padding change.** -/
theorem padPresent_mix (nat₁ : NaturalPres R hV pres₁) (χ₁ : E₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : E₂ ⊗ M ⟶ M ⊗ X₂)
    (W H : BimCat (cornerRefFrobenius hV)) :
    Coord.permMatrix (Equiv.prodAssoc Ya Yb ((M ⊗ W) ⊗ H).bim.ι).symm *
        ((1 : Matrix Ya Ya ℂ) ⊗ₖ (pres₂ ((M ⊗ W) ⊗ H) * padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H))) *
        (pres₁ ((M ⊗ (X₂ ⊗ W)) ⊗ H) * padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ (X₂ ⊗ W) H)) *
        BimCat.mat ((M ◁ (α_ X₁ X₂ W).hom) ▷ H) =
      presentMix R hV pres₁ pres₂ ((M ⊗ W) ⊗ H) * padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) := by
  have nat := nat₁ _ _ (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)
  have k : ((1 : Matrix Ya Ya ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) *
      pres₁ ((M ⊗ (X₂ ⊗ W)) ⊗ H) =
      cutRowsFin R hV (pres₁ (E₂ ⊗ ((M ⊗ W) ⊗ H))) *
        BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ)
          (BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) := nat.symm
  have m : BimCat.tmat (M := E₁) (M' := E₁) (1 : Matrix E₁.bim.ι E₁.bim.ι ℂ)
        (BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) *
      (padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ (X₂ ⊗ W) H) *
        BimCat.mat ((M ◁ (α_ X₁ X₂ W).hom) ▷ H)) =
      padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) := by
    have e := congrArg BimCat.mat (padLeftMapMix.eq_1 BimCat.bimMonoidalDagger χ₁ χ₂ W H)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at e
    exact (Matrix.mul_assoc _ _ _).symm.trans e.symm
  have kr : ((1 : Matrix Ya Ya ℂ) ⊗ₖ (pres₂ ((M ⊗ W) ⊗ H) *
      padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H))) =
      ((1 : Matrix Ya Ya ℂ) ⊗ₖ pres₂ ((M ⊗ W) ⊗ H)) *
        ((1 : Matrix Ya Ya ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold presentMix
  rw [kr, ← m]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Ya Ya ℂ) ⊗ₖ padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ W H)), k]
  simp only [Matrix.mul_assoc]

/-- **Two presented letters read `φ : X₁ ⊗ X₂ → X₂ ⊗ X₁` as `T`** when the padding changes carry `φ` to a map `g` of
the two letters read as `T`. -/
theorem padPresent_mix_reads (χ₁ : E₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : E₂ ⊗ M ⟶ M ⊗ X₂) {φ : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁}
    {g : E₁ ⊗ E₂ ⟶ E₂ ⊗ E₁} {T : Matrix (Yb × Ya) (Ya × Yb) ℂ}
    (hT : ReadsMix R hV pres₁ pres₂ g T) (W H : BimCat (cornerRefFrobenius hV))
    (hφ : ((M ◁ (φ ▷ W)) ▷ H) ≫ padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H =
      padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H ≫ (α_ E₁ E₂ ((M ⊗ W) ⊗ H)).inv ≫
        (g ▷ ((M ⊗ W) ⊗ H)) ≫ (α_ E₂ E₁ ((M ⊗ W) ⊗ H)).hom) :
    presentMix R hV pres₂ pres₁ ((M ⊗ W) ⊗ H) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H) * BimCat.mat ((M ◁ (φ ▷ W)) ▷ H) =
      (T ⊗ₖ (1 : Matrix ((M ⊗ W) ⊗ H).bim.ι ((M ⊗ W) ⊗ H).bim.ι ℂ)) *
        (presentMix R hV pres₁ pres₂ ((M ⊗ W) ⊗ H) *
          padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H)) := by
  have m : padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W H) * BimCat.mat ((M ◁ (φ ▷ W)) ▷ H) =
      matCutMix R hV ((α_ E₁ E₂ ((M ⊗ W) ⊗ H)).inv ≫ (g ▷ ((M ⊗ W) ⊗ H)) ≫ (α_ E₂ E₁ ((M ⊗ W) ⊗ H)).hom) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W H) :=
    (BimCat.mat_comp _ _).symm.trans ((congrArg BimCat.mat hφ).trans (BimCat.mat_comp _ _))
  rw [Matrix.mul_assoc, m, ← Matrix.mul_assoc (presentMix R hV pres₂ pres₁ ((M ⊗ W) ⊗ H)), hT,
    Matrix.mul_assoc]

end PresentedPad

end Presented

/-! ### Padded presentations of words presented by a natural family -/

section WordPresented

open ReadWords Detectors

variable {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h : L}

/-- **A padded presentation of a word presents it** through a family of free presentations of a letter `E` and a pad
factor `χ : E ⊗ M → M ⊗ X`: its left presentation at every word is the free presentation after the padding change. -/
def PresentsL {X : Words read}
    (Pr : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X)
    {E : BimCat (cornerRefFrobenius hV)}
    (pres : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E Z).d) ℂ)
    (χ : E ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X) : Prop :=
  ∀ A : Words read, Coord.mat (Pr.presL A).hom =
    pres ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) *
      padMatL (padLeftMap BimCat.bimMonoidalDagger χ (SymPlGH.Decision.Spaces.Words.real read A) (read h))

/-- The padded presentation of a letter of a probe presents it through the free presentations of its cut. -/
theorem wordPadding_presentsL {x : L} {D : BimCat (cornerRefFrobenius hV)} {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : F.Carrier Y) (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
    {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
    (χ : D ⊗ read m ⟶ read m ⊗ read x) (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _)
    (χ' : read h ⊗ D ⟶ read x ⊗ read h) (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _)
    (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (pF : UnitCommutes z (FO R hV hp P pP)) (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g) :
    PresentsL R hV (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (fun Z => presentCut R hV hp P Z pP ι) χ :=
  fun _ => rfl

variable {X₁ X₂ : Words read} {E₁ E₂ : BimCat (cornerRefFrobenius hV)}
  {Pr₁ : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X₁}
  {Pr₂ : PaddingPresentations (BimCat.wordCoordReading read) (.letter m) (.letter h) X₂}
  {pres₁ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr₁.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E₁ Z).d) ℂ}
  {pres₂ : ∀ Z : BimCat (cornerRefFrobenius hV), Matrix (Pr₂.Xo.ι × Z.bim.ι) (Fin (BimCat.bc E₂ Z).d) ℂ}
  {χ₁ : E₁ ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X₁}
  {χ₂ : E₂ ⊗ read m ⟶ read m ⊗ SymPlGH.Decision.Spaces.Words.real read X₂}

/-- **The left presentation of the tensor of two presented words** is the presentation of the two letters after the
two-letter padding change. -/
theorem tensor_presentsMix (h₁ : PresentsL R hV Pr₁ pres₁ χ₁) (h₂ : PresentsL R hV Pr₂ pres₂ χ₂)
    (nat₁ : NaturalPres R hV pres₁) (A : Words read) :
    Coord.mat ((PaddingPresentations.tensor Pr₁ Pr₂).presL A).hom =
      presentMix R hV pres₁ pres₂ ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) *
        padMatL (padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ (SymPlGH.Decision.Spaces.Words.real read A)
          (read h)) := by
  have e : Coord.mat ((PaddingPresentations.tensor Pr₁ Pr₂).presL A).hom =
      Coord.permMatrix (Equiv.prodAssoc Pr₁.Xo.ι Pr₂.Xo.ι
        ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι).symm *
        ((1 : Matrix Pr₁.Xo.ι Pr₁.Xo.ι ℂ) ⊗ₖ @id
          (Matrix (Pr₂.Xo.ι × ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h).bim.ι)
            ((read m ⊗ (SymPlGH.Decision.Spaces.Words.real read X₂ ⊗ SymPlGH.Decision.Spaces.Words.real read A)) ⊗
              read h).bim.ι ℂ) (Coord.mat (Pr₂.presL A).hom)) *
        @id (Matrix (Pr₁.Xo.ι × ((read m ⊗ (SymPlGH.Decision.Spaces.Words.real read X₂ ⊗
            SymPlGH.Decision.Spaces.Words.real read A)) ⊗ read h).bim.ι)
            ((read m ⊗ (SymPlGH.Decision.Spaces.Words.real read X₁ ⊗ (SymPlGH.Decision.Spaces.Words.real read X₂ ⊗
              SymPlGH.Decision.Spaces.Words.real read A))) ⊗ read h).bim.ι ℂ) (Coord.mat (Pr₁.presL (X₂ ⊗ A)).hom) *
        BimCat.mat ((read m ◁ (α_ (SymPlGH.Decision.Spaces.Words.real read X₁)
          (SymPlGH.Decision.Spaces.Words.real read X₂) (SymPlGH.Decision.Spaces.Words.real read A)).hom) ▷
            read h) := rfl
  rw [e, h₁, h₂]
  exact padPresent_mix R hV pres₁ pres₂ nat₁ χ₁ χ₂ _ _

/-- **The padded presentations of two presented words read a map `φ : X₁ ⊗ X₂ → X₂ ⊗ X₁` as `T`** when the padding
changes carry `φ` to a map `g` of the two letters read as `T`. -/
theorem tensor_mix_readsL (h₁ : PresentsL R hV Pr₁ pres₁ χ₁) (h₂ : PresentsL R hV Pr₂ pres₂ χ₂)
    (nat₁ : NaturalPres R hV pres₁) (nat₂ : NaturalPres R hV pres₂)
    {φ : SymPlGH.Decision.Spaces.Words.real read X₁ ⊗ SymPlGH.Decision.Spaces.Words.real read X₂ ⟶
      SymPlGH.Decision.Spaces.Words.real read X₂ ⊗ SymPlGH.Decision.Spaces.Words.real read X₁}
    {g : E₁ ⊗ E₂ ⟶ E₂ ⊗ E₁} {T : Matrix (Pr₂.Xo.ι × Pr₁.Xo.ι) (Pr₁.Xo.ι × Pr₂.Xo.ι) ℂ}
    (hT : ReadsMix R hV pres₁ pres₂ g T)
    (hφ : ∀ W, ((read m ◁ (φ ▷ W)) ▷ read h) ≫ padLeftMapMix BimCat.bimMonoidalDagger χ₂ χ₁ W (read h) =
      padLeftMapMix BimCat.bimMonoidalDagger χ₁ χ₂ W (read h) ≫ (α_ E₁ E₂ ((read m ⊗ W) ⊗ read h)).inv ≫
        (g ▷ ((read m ⊗ W) ⊗ read h)) ≫ (α_ E₂ E₁ ((read m ⊗ W) ⊗ read h)).hom) :
    PaddingPresentations.ReadsL₂ (PaddingPresentations.tensor Pr₁ Pr₂) (PaddingPresentations.tensor Pr₂ Pr₁)
      (InducedCategory.homMk φ) (Coord.ofMat (X := Pr₁.Xo ⊗ Pr₂.Xo) (Y := Pr₂.Xo ⊗ Pr₁.Xo) T) := by
  intro A
  have hT₂ := tensor_presentsMix R hV h₂ h₁ nat₂ A
  have hT₁ := tensor_presentsMix R hV h₁ h₂ nat₁ A
  have rd := padPresent_mix_reads R hV pres₁ pres₂ χ₁ χ₂ hT
    (SymPlGH.Decision.Spaces.Words.real read A) (read h) (hφ (SymPlGH.Decision.Spaces.Words.real read A))
  rw [← Category.assoc, Iso.eq_comp_inv]
  ext1
  rw [Coord.mat_comp, Coord.mat_comp, hT₂, hT₁]
  exact rd

end WordPresented

end SymPlGH.Evaluation.Odd.Fine
