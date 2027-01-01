module

public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso

/-!
# Openings of natural maps of carriers at a component (Lemma 13.19)

Lemma 13.19, Lemma 15.16 (actual opened maps are composites of openings of actual maps natural
for the passages of the reference).

For two carriers opened at a component through passages `c₁`, `c₂` and a matrix `f : Y₁ → Y₂` natural
for them (`c₂ (1 ⊗ f) = (f ⊗ 1) c₁`, `OpenedCarrierData.PassNatural`):

* `openedRight_natural`: `f` intertwines the right actions of the reference;
* `openedHom f : F(Y₁) ⟶ F(Y₂)` in `BimCat`, with matrix `1 ⊗ f`; it respects identities,
  composition and adjoints (`openedHom_id`, `openedHom_comp`, `adj_openedHom`);
* on a slot resolution a natural map of carriers (`Carrier.Hom`) is natural for the compressed
  passages (`passNatural_of_hom`), so it opens to `carrierHom`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable {D₁ D₂ D₃ : OpenedCarrierData laws std hV hp}

/-- **A matrix natural for the two passages**: `c₂ (1 ⊗ f) = (f ⊗ 1) c₁`. -/
def PassNatural (D₁ D₂ : OpenedCarrierData laws std hV hp) (f : Matrix D₂.Y D₁.Y ℂ) : Prop :=
  D₂.c * ((1 : Matrix X X ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix X X ℂ)) * D₁.c

/-- A passage-natural matrix intertwines the adjoint passages. -/
theorem PassNatural.adj_mul {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) :
    D₂.cᴴ * (f ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ f) * D₁.cᴴ := by
  calc D₂.cᴴ * (f ⊗ₖ (1 : Matrix X X ℂ))
      = D₂.cᴴ * ((f ⊗ₖ (1 : Matrix X X ℂ)) * D₁.c) * D₁.cᴴ := by
        simp only [Matrix.mul_assoc, D₁.cu', Matrix.mul_one]
    _ = D₂.cᴴ * D₂.c * ((1 : Matrix X X ℂ) ⊗ₖ f) * D₁.cᴴ := by
        rw [← hf, Matrix.mul_assoc D₂.cᴴ D₂.c]
    _ = _ := by rw [D₂.cu, Matrix.one_mul]

/-- Adjoints of passage-natural matrices are passage-natural. -/
theorem PassNatural.adjoint {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) :
    PassNatural D₂ D₁ fᴴ := by
  have h := congrArg conjTranspose hf.adj_mul
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose] at h
  exact h.symm

/-- The identity is passage-natural. -/
theorem PassNatural.id (D : OpenedCarrierData laws std hV hp) : PassNatural D D 1 := by
  unfold PassNatural
  rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- Passage-natural matrices compose. -/
theorem PassNatural.comp {f : Matrix D₂.Y D₁.Y ℂ} {g : Matrix D₃.Y D₂.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (hg : PassNatural D₂ D₃ g) : PassNatural D₁ D₃ (g * f) := by
  unfold PassNatural at *
  rw [show (1 : Matrix X X ℂ) ⊗ₖ (g * f) = ((1 : Matrix X X ℂ) ⊗ₖ g) * ((1 : Matrix X X ℂ) ⊗ₖ f) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    show (g * f) ⊗ₖ (1 : Matrix X X ℂ) = (g ⊗ₖ (1 : Matrix X X ℂ)) * (f ⊗ₖ (1 : Matrix X X ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

/-- **A natural matrix intertwines the right actions of the reference.** -/
theorem openedRight_natural {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) (T : Matrix X X ℂ) :
    openedRight m η D₂.c T * ((1 : Matrix X X ℂ) ⊗ₖ f) =
      ((1 : Matrix X X ℂ) ⊗ₖ f) * openedRight m η D₁.c T := by
  unfold openedRight
  have sw : ((1 : Matrix D₂.Y D₂.Y ℂ) ⊗ₖ frobRight m (T * η)) * (f ⊗ₖ (1 : Matrix X X ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix D₁.Y D₁.Y ℂ) ⊗ₖ frobRight m (T * η)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, Matrix.mul_assoc D₂.cᴴ, sw, ← Matrix.mul_assoc,
    hf.adj_mul]
  simp only [Matrix.mul_assoc]

/-- **The opening of a natural matrix** `1 ⊗ f : F(Y₁) ⟶ F(Y₂)`. -/
def openedHom (f : Matrix D₂.Y D₁.Y ℂ) (hf : PassNatural D₁ D₂ f) : D₁.letter ⟶ D₂.letter :=
  BimCat.ofMat ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f)
    (fun a => by
      rw [letter_left, letter_left]
      change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * ((Vᴴ * (Supported.pre a : Matrix X X ℂ) * V) ⊗ₖ
          (1 : Matrix D₁.Y D₁.Y ℂ)) =
        ((Vᴴ * (Supported.pre a : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) *
          ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f)
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one])
    (fun b => by
      rw [letter_right, letter_right]
      change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * (D₁.Wᴴ * openedRight m η D₁.c _ * D₁.W) =
        D₂.Wᴴ * openedRight m η D₂.c _ * D₂.W * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f)
      have e1 : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * D₁.Wᴴ = D₂.Wᴴ * ((1 : Matrix X X ℂ) ⊗ₖ f) := by
        rw [W_adj, W_adj, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]
      have e2 : D₂.W * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) = ((1 : Matrix X X ℂ) ⊗ₖ f) * D₁.W := by
        rw [W, W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc D₂.Wᴴ,
        ← openedRight_natural hf, Matrix.mul_assoc _ D₂.W, e2]
      simp only [Matrix.mul_assoc])

/-- The matrix of the opened map of `f` is `1 ⊗ₖ f`. -/
theorem mat_openedHom (f : Matrix D₂.Y D₁.Y ℂ) (hf : PassNatural D₁ D₂ f) :
    BimCat.mat (openedHom f hf) = ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) := rfl

/-- The opened map of the identity is the identity. -/
theorem openedHom_id (D : OpenedCarrierData laws std hV hp) :
    openedHom (1 : Matrix D.Y D.Y ℂ) (PassNatural.id D) = 𝟙 D.letter := by
  apply BimCat.mat_injective
  rw [mat_openedHom, BimCat.mat_id]
  exact one_kronecker_one

/-- Opened maps compose. -/
theorem openedHom_comp {f : Matrix D₂.Y D₁.Y ℂ} {g : Matrix D₃.Y D₂.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (hg : PassNatural D₂ D₃ g) :
    openedHom f hf ≫ openedHom g hg = openedHom (g * f) (hf.comp hg) := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, mat_openedHom, mat_openedHom, mat_openedHom]
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) =
    (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (g * f)
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- The adjoint of an opened map is the opened map of the adjoint. -/
theorem adj_openedHom {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) :
    BimCat.adj (openedHom f hf) = openedHom fᴴ hf.adjoint := by
  apply BimCat.mat_injective
  rw [BimCat.mat_adj, mat_openedHom, mat_openedHom]
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f)ᴴ = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ fᴴ
  rw [conjTranspose_kronecker, conjTranspose_one]

end OpenedCarrierData

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}
  {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ} (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **A natural map of carriers is natural for the compressed passages.** -/
theorem passNatural_of_hom {f : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P Q f) (passP passQ) :
    OpenedCarrierData.PassNatural (carrierData R P hV' hp' passP) (carrierData R Q hV' hp' passQ) f :=
  (matrixCarrierNaturality_iff_block _ _ f).mpr fun a b => CodeFamily.Carrier.Hom.compPass R hf a b

/-- **(for Lemma 15.17) at a component: the opening of a natural map of carriers.** -/
def carrierHom {f : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P Q f) (passP passQ) :
    (carrierData R P hV' hp' passP).letter ⟶ (carrierData R Q hV' hp' passQ).letter :=
  OpenedCarrierData.openedHom f (passNatural_of_hom R hV' hp' hf passP passQ)

/-- The matrix of the opening of a carrier map `f` is `1 ⊗ₖ f`. -/
theorem mat_carrierHom {f : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P Q f) (passP passQ) :
    BimCat.mat (carrierHom R hV' hp' hf passP passQ) = ((1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ f) :=
  rfl

end Resolution

end SymPlGH.Evaluation.Odd.Fine
