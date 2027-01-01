module

public import SymPlGH.Evaluation.Odd.Fine.DescentReading
public import SymPlGH.Evaluation.Odd.Chains.PaddingTwo
public import SymPlGH.Evaluation.Odd.Detectors.PaddingReads
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices
public import SymPlGH.Evaluation.Odd.Fine.PresentCutMix

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-fold free presentations of the cut probe (Lemma 15.16)

Lemma 15.16 (the free presentations `pK ⊗ D_L` and `D_L ⊗ pK` of the
cut probe, applied to each letter of a word in the probe: on a tensor product the left changes are applied from
left to right and the right changes from right to left).

* `unitLeft_cut`: the position acts as the identity on the left of the cut `D`;
* `presentCut₂ Z`, `presentCutRight₂ Z`: the presentations of `D ⊗_K (D ⊗_K Z)` by `(Y × Y) × Z` and of
  `(Z ⊗_K D) ⊗_K D` by `Z × (Y × Y)`, the free presentation of the cut applied twice (`presentCut₂_unitary`);
* `ReadsCut₂ g Q`, `ReadsCutRight₂ g Q`: the two-fold presentations read a map `g` of the two letters
  `D ⊗ D` as `Q`;
* `padPresentL_two`, `padPresentR_two`: the padded presentations of two letters, composed, are the
  two-fold presentations after the two-letter padding changes `padLeftMap₂`, `padRightMap₂`;
  `padPresentL_two_reads`, `padPresentR_two_reads`: they read a map `φ` of the two letters as `Q` when the
  padding change carries `φ` to a map `g` read as `Q`;
* `wordPadding_tensor_readsL`, `wordPadding_tensor_readsR` (coordinates of words) and
  `Shores.chainPadding_tensor_readsL`, `Shores.chainPadding_tensor_readsR` (the padding at a shore of shores on one
  wire; `chainPadding_tensor_readsL`, `chainPadding_tensor_readsR` at the two shores of the support pair): **the
  padded presentations of `P ⊗ P` read the descent `descend₂ (g ⊗ 1_M)` of a map `g` of the two cut letters
  commuting with the cabled host passage as the matrix `Q` by which the two-fold presentations read `g`.**

The left forms are the case of one carrier, one cut and one Morita factor of the presentations of the cuts of two
letters of two probes (PresentCutMix): `presentCut₂` is `presentCutMix` with equal letters, and `presentCut₂_unitary`,
`padPresentL_two`, `padPresentL_two_reads` and `wordPadding_tensor_readsL` are instances of `presentCutMix_unitary`,
`padPresentL_mix`, `padPresentL_mix_reads` and `wordPadding_mix_readsL`.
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
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (Z : BimCat (cornerRefFrobenius hV))

section TwoCut

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- The position acts as the identity on the left of the cut. -/
theorem unitLeft_cut (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) : unitLeft z D = 𝟙 D := by
  calc unitLeft z D = unitLeft z D ≫ ι ≫ BimCat.adj ι := by rw [iso, Category.comp_id]
    _ = ι ≫ unitLeft z (FO R hV hp P pP) ≫ BimCat.adj ι := by
        rw [← Category.assoc, unitLeft_natural, Category.assoc]
    _ = ι ≫ (BimCat.adj ι ≫ ι) ≫ BimCat.adj ι := by rw [range]
    _ = 𝟙 D := by rw [Category.assoc, reassoc_of% iso, iso]

/-- **The two-fold free presentation of the cut**: `D ⊗_K (D ⊗_K Z) ≅ (Y × Y) × Z` (the presentation of
`D ⊗ Z` after that of `D ⊗ (D ⊗ Z)`). -/
def presentCut₂ : Matrix ((Y × Y) × Z.bim.ι) (Fin (BimCat.bc D (D ⊗ Z)).d) ℂ :=
  presentCutMix R hV hp P P pP pP ι ι Z

/-- **The two-fold presentation reads a map `g` of the two letters as `Q`** on every padded object. -/
def ReadsCut₂ (g : D ⊗ D ⟶ D ⊗ D) (Q : Matrix (Y × Y) (Y × Y) ℂ) : Prop :=
  ReadsCutMix R hV hp P P pP pP ι ι g Q

/-- A matrix with rows `(W ⊗ D) × Y` read with the coordinates `Fin × Y` of the balanced product. -/
def asFinR {D W : BimCat (cornerRefFrobenius hV)} {X : Type} (N : Matrix ((W ⊗ D).bim.ι × Y) X ℂ) :
    Matrix (Fin (BimCat.bc W D).d × Y) X ℂ :=
  N

/-- **The two-fold right free presentation of the cut**: `(Z ⊗_K D) ⊗_K D ≅ Z × (Y × Y)` (the right
presentation of `Z ⊗ D` after that of `(Z ⊗ D) ⊗ D`). -/
def presentCutRight₂ : Matrix (Z.bim.ι × (Y × Y)) (Fin (BimCat.bc (Z ⊗ D) D).d) ℂ :=
  Coord.permMatrix (Equiv.prodAssoc Z.bim.ι Y Y) *
    (presentCutRight R hV hp P Z pP ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
    asFinR R hV (presentCutRight R hV hp P (Z ⊗ D) pP ι)

/-- The matrix of an endomorphism of `(W ⊗ D) ⊗ D` in the coordinates of the balanced product. -/
def matCutR₂ {D W : BimCat (cornerRefFrobenius hV)} (f : (W ⊗ D) ⊗ D ⟶ (W ⊗ D) ⊗ D) :
    Matrix (Fin (BimCat.bc (W ⊗ D) D).d) (Fin (BimCat.bc (W ⊗ D) D).d) ℂ :=
  BimCat.mat f

/-- **The two-fold right presentation reads a map `g` of the two letters as `Q`** on every padded
object. -/
def ReadsCutRight₂ (g : D ⊗ D ⟶ D ⊗ D) (Q : Matrix (Y × Y) (Y × Y) ℂ) : Prop :=
  ∀ W : BimCat (cornerRefFrobenius hV), presentCutRight₂ R hV hp P W pP ι *
    matCutR₂ R hV ((α_ W D D).hom ≫ (W ◁ g) ≫ (α_ W D D).inv) =
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ Q) * presentCutRight₂ R hV hp P W pP ι

/-- The matrix of a map into a balanced product `W ⊗ D`, in the coordinates of the product. -/
def matIntoR {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D) :
    Matrix (Fin (BimCat.bc W D).d) X.bim.ι ℂ :=
  BimCat.mat f

/-- The matrix of a map into a balanced product `D ⊗ W`, in the coordinates of the product. -/
def matIntoL {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W) :
    Matrix (Fin (BimCat.bc D W).d) X.bim.ι ℂ :=
  BimCat.mat f

section TwoPad

variable {M X : BimCat (cornerRefFrobenius hV)}

/-- **The left presentations of two letters compose to the two-fold presentation of the cut after the
two-letter padding change.** -/
theorem padPresentL_two (χ : D ⊗ M ⟶ M ⊗ X) (W H : BimCat (cornerRefFrobenius hV)) :
    Coord.permMatrix (Equiv.prodAssoc Y Y ((M ⊗ W) ⊗ H).bim.ι).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ padPresentL R hV hp P pP ι χ W H) *
        padPresentL R hV hp P pP ι χ (X ⊗ W) H * BimCat.mat ((M ◁ (α_ X X W).hom) ▷ H) =
      presentCut₂ R hV hp P ((M ⊗ W) ⊗ H) pP ι *
        matIntoL R hV (padLeftMap₂ BimCat.bimMonoidalDagger χ W H) :=
  padPresentL_mix R hV hp P P pP pP ι ι χ χ W H

variable {H : BimCat (cornerRefFrobenius hV)}

/-- **The right presentations of two letters compose to the two-fold right presentation of the cut after
the two-letter right padding change.** -/
theorem padPresentR_two (χ' : H ⊗ D ⟶ X ⊗ H) (M W : BimCat (cornerRefFrobenius hV)) :
    Coord.permMatrix (Equiv.prodAssoc ((M ⊗ W) ⊗ H).bim.ι Y Y) *
        (padPresentR R hV hp P pP ι χ' M W ⊗ₖ (1 : Matrix Y Y ℂ)) *
        padPresentR R hV hp P pP ι χ' M (W ⊗ X) * BimCat.mat ((M ◁ (α_ W X X).inv) ▷ H) =
      presentCutRight₂ R hV hp P ((M ⊗ W) ⊗ H) pP ι *
        matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W) := by
  have nat := presentCutRight_natural R hV hp P ((M ⊗ (W ⊗ X)) ⊗ H) pP ι
    (padRightMap BimCat.bimMonoidalDagger χ' M W)
  have k : (matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M W) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      presentCutRight R hV hp P ((M ⊗ (W ⊗ X)) ⊗ H) pP ι =
      asFinR R hV (presentCutRight R hV hp P (((M ⊗ W) ⊗ H) ⊗ D) pP ι) *
        BimCat.tmat (N := D) (N' := D) (BimCat.mat (padRightMap BimCat.bimMonoidalDagger χ' M W))
          (1 : Matrix D.bim.ι D.bim.ι ℂ) := nat.symm
  have m : BimCat.tmat (N := D) (N' := D) (BimCat.mat (padRightMap BimCat.bimMonoidalDagger χ' M W))
        (1 : Matrix D.bim.ι D.bim.ι ℂ) *
      (matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M (W ⊗ X)) *
        BimCat.mat ((M ◁ (α_ W X X).inv) ▷ H)) =
      matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W) := by
    have e := congrArg BimCat.mat (padRightMap₂.eq_1 BimCat.bimMonoidalDagger χ' M W)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerRight'] at e
    exact (Matrix.mul_assoc _ _ _).symm.trans e.symm
  have kr : ((presentCutRight R hV hp P ((M ⊗ W) ⊗ H) pP ι *
      matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M W)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (presentCutRight R hV hp P ((M ⊗ W) ⊗ H) pP ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M W) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change Coord.permMatrix (Equiv.prodAssoc ((M ⊗ W) ⊗ H).bim.ι Y Y) *
        ((presentCutRight R hV hp P ((M ⊗ W) ⊗ H) pP ι *
          matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M W)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (presentCutRight R hV hp P ((M ⊗ (W ⊗ X)) ⊗ H) pP ι *
          matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M (W ⊗ X))) *
        BimCat.mat ((M ◁ (α_ W X X).inv) ▷ H) =
      Coord.permMatrix (Equiv.prodAssoc ((M ⊗ W) ⊗ H).bim.ι Y Y) *
          (presentCutRight R hV hp P ((M ⊗ W) ⊗ H) pP ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
          asFinR R hV (presentCutRight R hV hp P (((M ⊗ W) ⊗ H) ⊗ D) pP ι) *
        matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W)
  rw [kr, ← m]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matIntoR R hV (padRightMap BimCat.bimMonoidalDagger χ' M W) ⊗ₖ (1 : Matrix Y Y ℂ)), k]
  simp only [Matrix.mul_assoc]

/-- **The two-letter right presentation reads `φ` as `Q`** when the two-letter right padding change
carries `φ` to a map `g` of the two letters read as `Q` by the two-fold right presentation of the cut. -/
theorem padPresentR_two_reads (χ' : H ⊗ D ⟶ X ⊗ H) {φ : X ⊗ X ⟶ X ⊗ X} {g : D ⊗ D ⟶ D ⊗ D}
    {Q : Matrix (Y × Y) (Y × Y) ℂ} (hQ : ReadsCutRight₂ R hV hp P pP ι g Q) (M W : BimCat (cornerRefFrobenius hV))
    (hφ : ((M ◁ (W ◁ φ)) ▷ H) ≫ padRightMap₂ BimCat.bimMonoidalDagger χ' M W =
      padRightMap₂ BimCat.bimMonoidalDagger χ' M W ≫ (α_ ((M ⊗ W) ⊗ H) D D).hom ≫ (((M ⊗ W) ⊗ H) ◁ g) ≫
        (α_ ((M ⊗ W) ⊗ H) D D).inv) :
    presentCutRight₂ R hV hp P ((M ⊗ W) ⊗ H) pP ι * matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W) *
        BimCat.mat ((M ◁ (W ◁ φ)) ▷ H) =
      ((1 : Matrix ((M ⊗ W) ⊗ H).bim.ι ((M ⊗ W) ⊗ H).bim.ι ℂ) ⊗ₖ Q) *
        (presentCutRight₂ R hV hp P ((M ⊗ W) ⊗ H) pP ι *
          matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W)) := by
  have m : matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W) * BimCat.mat ((M ◁ (W ◁ φ)) ▷ H) =
      matCutR₂ R hV ((α_ ((M ⊗ W) ⊗ H) D D).hom ≫ (((M ⊗ W) ⊗ H) ◁ g) ≫ (α_ ((M ⊗ W) ⊗ H) D D).inv) *
        matIntoR R hV (padRightMap₂ BimCat.bimMonoidalDagger χ' M W) :=
    (BimCat.mat_comp _ _).symm.trans ((congrArg BimCat.mat hφ).trans (BimCat.mat_comp _ _))
  rw [Matrix.mul_assoc, m, ← Matrix.mul_assoc (presentCutRight₂ R hV hp P ((M ⊗ W) ⊗ H) pP ι), hQ,
    Matrix.mul_assoc]

end TwoPad

end TwoCut

/-- A unitary intertwiner conjugates. -/
private theorem conj_of_intertwine₂ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {T : Matrix α β ℂ} {N : Matrix β β ℂ} {Q : Matrix α α ℂ} (hu : Tᴴ * T = 1) (h : T * N = Q * T) :
    N = Tᴴ * Q * T := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hu, Matrix.one_mul]

section WordPair

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}
  (χ : D ⊗ read m ⟶ read m ⊗ read x)
  (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
  (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
  (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
  (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
  (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- The left presentation of two probe letters in the coordinates of words is the two-fold
presentation of the cut after the two-letter padding change. -/
theorem wordPadding_tensor_presL (A : Words read) :
    Coord.mat ((PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presL A).hom =
    presentCut₂ R hV hp P ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) pP ι *
      matIntoL R hV
        (padLeftMap₂ BimCat.bimMonoidalDagger χ (SymPlGH.Decision.Spaces.Words.real read A) (read h)) :=
  padPresentL_two R hV hp P pP ι χ _ _

/-- **The padded presentations of two probe letters read a map `φ` of the two letters as `Q`** when the
two-letter padding change carries `φ` to a map `g` of the two letters of the cut read as `Q` by the
two-fold presentation. -/
theorem wordPadding_tensor_readsL {φ : read x ⊗ read x ⟶ read x ⊗ read x} {g : D ⊗ D ⟶ D ⊗ D}
    {Q : Matrix (Y × Y) (Y × Y) ℂ} (hQ : ReadsCut₂ R hV hp P pP ι g Q)
    (hφ : ∀ W, ((read m ◁ (φ ▷ W)) ▷ read h) ≫ padLeftMap₂ BimCat.bimMonoidalDagger χ W (read h) =
      padLeftMap₂ BimCat.bimMonoidalDagger χ W (read h) ≫ (α_ D D ((read m ⊗ W) ⊗ read h)).inv ≫
        (g ▷ ((read m ⊗ W) ⊗ read h)) ≫ (α_ D D ((read m ⊗ W) ⊗ read h)).hom) :
    (PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).ReadsL
      (InducedCategory.homMk φ) (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩ ⊗ ⟨Y⟩) Q) :=
  wordPadding_mix_readsL R hV hp P P pP pP ι ι χ hχ χ' hχ' χ hχ χ' hχ' iso range pF iso range pF hM hH hM hH lc rc hQ hφ

/-- The right presentation of two probe letters in the coordinates of words is the two-fold right
presentation of the cut after the two-letter right padding change. -/
theorem wordPadding_tensor_presR (A : Words read) :
    Coord.mat ((PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).hom =
    presentCutRight₂ R hV hp P ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) pP ι *
      matIntoR R hV
        (padRightMap₂ BimCat.bimMonoidalDagger χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A)) :=
  padPresentR_two R hV hp P pP ι χ' _ _

/-- **The right padded presentations of two probe letters read a map `φ` of the two letters as `Q`** when
the two-letter right padding change carries `φ` to a map `g` of the two letters of the cut read as `Q`
by the two-fold right presentation. -/
theorem wordPadding_tensor_readsR {φ : read x ⊗ read x ⟶ read x ⊗ read x} {g : D ⊗ D ⟶ D ⊗ D}
    {Q : Matrix (Y × Y) (Y × Y) ℂ} (hQ : ReadsCutRight₂ R hV hp P pP ι g Q)
    (hφ : ∀ W, ((read m ◁ (W ◁ φ)) ▷ read h) ≫ padRightMap₂ BimCat.bimMonoidalDagger χ' (read m) W =
      padRightMap₂ BimCat.bimMonoidalDagger χ' (read m) W ≫ (α_ ((read m ⊗ W) ⊗ read h) D D).hom ≫
        (((read m ⊗ W) ⊗ read h) ◁ g) ≫ (α_ ((read m ⊗ W) ⊗ read h) D D).inv) :
    (PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).ReadsR
      (InducedCategory.homMk φ) (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩ ⊗ ⟨Y⟩) Q) := by
  intro A
  have hT := wordPadding_tensor_presR R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc A
  have hU : Coord.dagger.adjoint ((PaddingPresentations.tensor
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).hom =
      ((PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
        (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).inv :=
    (PaddingPresentations.tensor (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR_unitary A
  have hinv : Coord.mat ((PaddingPresentations.tensor
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).inv =
      (Coord.mat ((PaddingPresentations.tensor
        (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
        (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).hom)ᴴ := by
    rw [← hU]; rfl
  have hu := congrArg Coord.mat ((PaddingPresentations.tensor
    (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
    (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)).presR A).hom_inv_id
  rw [Coord.mat_comp, Coord.mat_id, hinv] at hu
  have rd := padPresentR_two_reads R hV hp P pP ι χ' hQ (read m) (SymPlGH.Decision.Spaces.Words.real read A)
    (hφ (SymPlGH.Decision.Spaces.Words.real read A))
  rw [← hT] at rd
  ext1
  rw [Coord.mat_comp, Coord.mat_comp, hinv]
  exact conj_of_intertwine₂ hu rd

end WordPair

section ChainPair

open ReadWords Detectors

variable (pP : CPass R V P)
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}

section Shores

variable {τ : Type} (Sh : Shores act' τ) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

end Shores

variable (I : SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) act') (s : Bool)
  (ι : (shoreAt I s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (shoreAt I s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (shoreAt I s).S.G.p (FO R hV hp P pP)) (hsd : (shoreAt I s).S.A.SnakeDual)

end ChainPair

end SymPlGH.Evaluation.Odd.Fine
