module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorNat
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence

/-!
# Coherence of the opened tensor comparison Lemma 13.19, Lemma 13.25

Lemma 13.19 (the bimodule opening; `F` is a strong monoidal dagger functor that keeps the separability
idempotent of `A_L`), Lemmas 13.19 and 13.25 (the tensor rule of opened maps; crossings extend to words by
cabling), Section 44 (the balanced product, its unitary identifications suppressed).

At a passing component of the reference, write `F(P)` for the opening of a carrier and
`Φ_(P,Q) : F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` for the opened tensor comparison (`carrierTensorIso`).

* `carrierTensorIso_natural`: `Φ` is natural for the openings of natural maps of carriers.
* `jt_assoc_mat`: the record's multiplication maps are associative, read with the associator of the
  carriers and the reassociation of the Kronecker factors.
* `OpenedCarrierData.tensorIso_assoc`, `carrierTensorIso_assoc`: `Φ` is coherent with the associator
  of `BimCat` and the opening of the associator of the carriers,
  `(Φ_(P,Q) ▷ F(S)) ≫ Φ_(PQ,S) ≫ F(a⁻¹) = α ≫ (F(P) ◁ Φ_(Q,S)) ≫ Φ_(P,QS)`;
  `carrierTensorIso_assoc'` is the same square with `F(a)` on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains OrderedCoordinateMatrix
open scoped Kronecker

section Reindex

variable {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Reading the inverse associator of the carriers after a matrix reindexes its rows. -/
theorem one_kron_assocMat_adj_mul_apply (N : Matrix (D × ((A × B) × C)) E ℂ) (d : D) (a : A)
    (b : B) (c : C) (e : E) :
    (((1 : Matrix D D ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A B C)ᴴ) * N) (d, (a, (b, c))) e =
      N (d, ((a, b), c)) e := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (d, ((a, b), c))]
  · simp [CodeFamily.Carrier.assocMat, kroneckerMap_apply, conjTranspose_apply]
  · rintro ⟨d', ⟨⟨a', b'⟩, c'⟩⟩ _ h
    simp only [kroneckerMap_apply, conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply,
      Matrix.one_apply]
    by_cases hd : d = d'
    · subst hd
      have : ¬(a' = a ∧ b' = b ∧ c' = c) := by
        rintro ⟨rfl, rfl, rfl⟩; exact h rfl
      simp [this]
    · simp [hd]
  · simp

/-- The reassociation matrix is a coisometry. -/
theorem assocMat_mul_conjTranspose :
    CodeFamily.Carrier.assocMat A B C * (CodeFamily.Carrier.assocMat A B C)ᴴ = 1 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [CodeFamily.Carrier.assocMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc, ite_and, apply_ite (starRingEnd ℂ)]

/-- The reassociation matrix is an isometry. -/
theorem assocMat_conjTranspose_mul :
    (CodeFamily.Carrier.assocMat A B C)ᴴ * CodeFamily.Carrier.assocMat A B C = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [CodeFamily.Carrier.assocMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc, ite_and, apply_ite (starRingEnd ℂ), eq_comm]

end Reindex

section Record

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]

/-- Two passages of the record with the same matrices are equal. -/
theorem refPassage_eq_of {Y : Type} [Fintype Y] [DecidableEq Y] {P Q : Record.RefPassage Λ Y ℂ}
    (hc : P.c = Q.c) (hi : P.cinv = Q.cinv) : P = Q := by
  cases P; cases Q
  simp only at hc hi
  subst hc; subst hi; rfl

/-- **The multiplication maps are associative** (`Record.jt_assoc`), read with the inverse
associator of the carriers on the left and the reassociation of the Kronecker factors on the
right. -/
theorem jt_assoc_mat (Al : Record.RegAlgebra Λ ℂ) (hA : Al.Assoc) (P₁ : Record.RefPassage Λ Y₁ ℂ)
    (P₂ : Record.RefPassage Λ Y₂ ℂ) (hP₂ : P₂.PassLeft Al) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Y₁ Y₂ Y₃)ᴴ) *
        Record.jt Al (P₁.cable P₂) Y₃ * (Record.jt Al P₁ Y₂ ⊗ₖ (1 : Matrix (Λ × Y₃) (Λ × Y₃) ℂ)) =
      Record.jt Al P₁ (Y₂ × Y₃) * ((1 : Matrix (Λ × Y₁) (Λ × Y₁) ℂ) ⊗ₖ Record.jt Al P₂ Y₃) *
        ofEquiv (Equiv.prodAssoc (Λ × Y₁) (Λ × Y₂) (Λ × Y₃)) := by
  have h := Record.jt_assoc (Y'' := Y₃) Al hA P₁ P₂ hP₂
  rw [mul_ofEquiv, ← h]
  ext ⟨i, y₁, y₂, y₃⟩ ⟨⟨c₁, c₂⟩, c₃⟩
  rw [Matrix.mul_assoc, one_kron_assocMat_adj_mul_apply]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_apply]

/-- `jt_assoc_mat` for a passage of the first two words equal to their cable. -/
theorem jt_assoc_mat' (Al : Record.RegAlgebra Λ ℂ) (hA : Al.Assoc) (P₁ : Record.RefPassage Λ Y₁ ℂ)
    (P₂ : Record.RefPassage Λ Y₂ ℂ) (hP₂ : P₂.PassLeft Al) (P₁₂ : Record.RefPassage Λ (Y₁ × Y₂) ℂ)
    (h : P₁₂ = P₁.cable P₂) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Y₁ Y₂ Y₃)ᴴ) *
        Record.jt Al P₁₂ Y₃ * (Record.jt Al P₁ Y₂ ⊗ₖ (1 : Matrix (Λ × Y₃) (Λ × Y₃) ℂ)) =
      Record.jt Al P₁ (Y₂ × Y₃) * ((1 : Matrix (Λ × Y₁) (Λ × Y₁) ℂ) ⊗ₖ Record.jt Al P₂ Y₃) *
        ofEquiv (Equiv.prodAssoc (Λ × Y₁) (Λ × Y₂) (Λ × Y₃)) := by
  subst h
  exact jt_assoc_mat Al hA P₁ P₂ hP₂

end Record

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- **The record passage of the opened tensor carrier is the cable of the two passages.** -/
theorem recPass_tensor (D₁ D₂ : OpenedCarrierData laws std hV hp)
    (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) :
    ((tensor D₁ D₂ c₃ hc passMul pass).recPass : Record.RefPassage X (D₁.Y × D₂.Y) ℂ) =
      D₁.recPass.cable D₂.recPass := by
  have e1 : c₃ = (D₁.recPass.cable D₂.recPass).c := by
    rw [hc]; exact successiveCarrierPassage_eq_cable D₁.cu D₁.cu' D₂.cu D₂.cu'
  have e2 : c₃ᴴ = (D₁.recPass.cable D₂.recPass).cinv := by
    rw [cable_cinv_eq D₁.cu D₁.cu' D₂.cu D₂.cu', hc]
  exact refPassage_eq_of e1 e2

/-- The comparison carries the left action of the corner (`tensorMap_left` on the coordinates of
the objects). -/
theorem tensorMap_hl (D₁ D₂ : OpenedCarrierData laws std hV hp)
    (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) (a : cornerAlg hV) :
    tensorMapB D₁ D₂ c₃ hc passMul pass *
        (D₁.letter.bim.left a ⊗ₖ (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) =
      (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.left a * tensorMapB D₁ D₂ c₃ hc passMul pass := by
  rw [letter_left, letter_left]
  exact tensorMap_left D₁ D₂ (Supported.pre a).2

/-- The comparison carries the right action of the corner. -/
theorem tensorMap_hr (D₁ D₂ : OpenedCarrierData laws std hV hp)
    (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) (b : (cornerAlg hV)ᵐᵒᵖ) :
    tensorMapB D₁ D₂ c₃ hc passMul pass *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ D₂.letter.bim.right b) =
      (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.right b * tensorMapB D₁ D₂ c₃ hc passMul pass := by
  rw [letter_right, letter_right]
  have e := tensorMap_right D₁ D₂ (Supported.pre (unop b) : Matrix X X ℂ)
  rw [← hc] at e
  exact e

section Assoc

variable (D₁ D₂ D₃ : OpenedCarrierData laws std hV hp)
  (c12 : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
  (hc12 : c12 = successiveCarrierPassage D₁.c D₂.c)
  (pm12 : ∀ y' v x y'' y, ∑ t, c12 (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c12 (y₁, s) (y'', y) * c12 (y', t) (x, y₁) * m v (t, s))
  (ps12 : PassesCarrier m η c12 (V * Vᴴ))
  (c23 : Matrix ((D₂.Y × D₃.Y) × X) (X × (D₂.Y × D₃.Y)) ℂ)
  (hc23 : c23 = successiveCarrierPassage D₂.c D₃.c)
  (pm23 : ∀ y' v x y'' y, ∑ t, c23 (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c23 (y₁, s) (y'', y) * c23 (y', t) (x, y₁) * m v (t, s))
  (ps23 : PassesCarrier m η c23 (V * Vᴴ))
  (c12_3 : Matrix (((D₁.Y × D₂.Y) × D₃.Y) × X) (X × ((D₁.Y × D₂.Y) × D₃.Y)) ℂ)
  (hc12_3 : c12_3 = successiveCarrierPassage (tensor D₁ D₂ c12 hc12 pm12 ps12).c D₃.c)
  (pm12_3 : ∀ y' v x y'' y, ∑ t, c12_3 (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c12_3 (y₁, s) (y'', y) * c12_3 (y', t) (x, y₁) * m v (t, s))
  (ps12_3 : PassesCarrier m η c12_3 (V * Vᴴ))
  (c1_23 : Matrix ((D₁.Y × (D₂.Y × D₃.Y)) × X) (X × (D₁.Y × (D₂.Y × D₃.Y))) ℂ)
  (hc1_23 : c1_23 = successiveCarrierPassage D₁.c (tensor D₂ D₃ c23 hc23 pm23 ps23).c)
  (pm1_23 : ∀ y' v x y'' y, ∑ t, c1_23 (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c1_23 (y₁, s) (y'', y) * c1_23 (y', t) (x, y₁) * m v (t, s))
  (ps1_23 : PassesCarrier m η c1_23 (V * Vᴴ))

/-- The comparison into the opening of `(Y₁ ⊗ Y₂) ⊗ Y₃`, on product coordinates. -/
def tensorMapL :
    Matrix (Fin r × ((D₁.Y × D₂.Y) × D₃.Y)) ((Fin r × (D₁.Y × D₂.Y)) × (Fin r × D₃.Y)) ℂ :=
  tensorMap (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃

/-- The comparison into the opening of `Y₁ ⊗ (Y₂ ⊗ Y₃)`, on product coordinates. -/
def tensorMapR :
    Matrix (Fin r × (D₁.Y × (D₂.Y × D₃.Y))) ((Fin r × D₁.Y) × (Fin r × (D₂.Y × D₃.Y))) ℂ :=
  tensorMap D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23)

/-- **The comparisons of the openings are associative**, on the Kronecker spaces. -/
theorem tensorMap_assoc :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) *
        tensorMapL D₁ D₂ D₃ c12 hc12 pm12 ps12 *
        (tensorMap D₁ D₂ ⊗ₖ (1 : Matrix (Fin r × D₃.Y) (Fin r × D₃.Y) ℂ)) =
      tensorMapR D₁ D₂ D₃ c23 hc23 pm23 ps23 *
        ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ tensorMap D₂ D₃) *
        ofEquiv (Equiv.prodAssoc (Fin r × D₁.Y) (Fin r × D₂.Y) (Fin r × D₃.Y)) := by
  set P12 : Record.RefPassage X (D₁.Y × D₂.Y) ℂ := (tensor D₁ D₂ c12 hc12 pm12 ps12).recPass
  have hT2 : tensorMapL D₁ D₂ D₃ c12 hc12 pm12 ps12 =
      (Vᴴ ⊗ₖ (1 : Matrix ((D₁.Y × D₂.Y) × D₃.Y) ((D₁.Y × D₂.Y) × D₃.Y) ℂ)) *
        Record.jt (refRegAlgebra laws) P12 D₃.Y *
        ((V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) ⊗ₖ D₃.W) := rfl
  have hT4 : tensorMapR D₁ D₂ D₃ c23 hc23 pm23 ps23 =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × (D₂.Y × D₃.Y)) (D₁.Y × (D₂.Y × D₃.Y)) ℂ)) *
        Record.jt (refRegAlgebra laws) D₁.recPass (D₂.Y × D₃.Y) *
        (D₁.W ⊗ₖ (V ⊗ₖ (1 : Matrix (D₂.Y × D₃.Y) (D₂.Y × D₃.Y) ℂ))) := rfl
  have key := jt_assoc_mat' (Y₃ := D₃.Y) (refRegAlgebra laws) (refRegAlgebra_assoc laws) D₁.recPass
    D₂.recPass D₂.recPass_passLeft P12 (recPass_tensor D₁ D₂ c12 hc12 pm12 ps12)
  change ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) *
        Record.jt (refRegAlgebra laws) P12 D₃.Y * (jMat D₁ D₂ ⊗ₖ (1 : Matrix (X × D₃.Y) (X × D₃.Y) ℂ)) =
      Record.jt (refRegAlgebra laws) D₁.recPass (D₂.Y × D₃.Y) *
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ jMat D₂ D₃) *
        ofEquiv (Equiv.prodAssoc (X × D₁.Y) (X × D₂.Y) (X × D₃.Y)) at key
  -- the inner comparisons, absorbed by the projections onto the component
  have W12 : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ =
      jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
    rw [← jMat_W D₁ D₂]
    unfold tensorMap
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have W23 : (V ⊗ₖ (1 : Matrix (D₂.Y × D₃.Y) (D₂.Y × D₃.Y) ℂ)) * tensorMap D₂ D₃ =
      jMat D₂ D₃ * (D₂.W ⊗ₖ D₃.W) := by
    rw [← jMat_W D₂ D₃]
    unfold tensorMap
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have L : ((V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) ⊗ₖ D₃.W) *
      (tensorMap D₁ D₂ ⊗ₖ (1 : Matrix (Fin r × D₃.Y) (Fin r × D₃.Y) ℂ)) =
      (jMat D₁ D₂ ⊗ₖ (1 : Matrix (X × D₃.Y) (X × D₃.Y) ℂ)) * ((D₁.W ⊗ₖ D₂.W) ⊗ₖ D₃.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, W12]
  have R : (D₁.W ⊗ₖ (V ⊗ₖ (1 : Matrix (D₂.Y × D₃.Y) (D₂.Y × D₃.Y) ℂ))) *
      ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ tensorMap D₂ D₃) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ jMat D₂ D₃) * (D₁.W ⊗ₖ (D₂.W ⊗ₖ D₃.W)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, W23]
  have S := bim_ofEquiv_assoc_kron D₁.W D₂.W D₃.W
  have A : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) *
      (Vᴴ ⊗ₖ (1 : Matrix ((D₁.Y × D₂.Y) × D₃.Y) ((D₁.Y × D₂.Y) × D₃.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × (D₂.Y × D₃.Y)) (D₁.Y × (D₂.Y × D₃.Y)) ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [hT2, hT4]
  calc ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) *
        ((Vᴴ ⊗ₖ (1 : Matrix ((D₁.Y × D₂.Y) × D₃.Y) ((D₁.Y × D₂.Y) × D₃.Y) ℂ)) *
          Record.jt (refRegAlgebra laws) P12 D₃.Y *
          ((V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) ⊗ₖ D₃.W)) *
        (tensorMap D₁ D₂ ⊗ₖ (1 : Matrix (Fin r × D₃.Y) (Fin r × D₃.Y) ℂ))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × (D₂.Y × D₃.Y)) (D₁.Y × (D₂.Y × D₃.Y)) ℂ)) *
          (((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) *
            Record.jt (refRegAlgebra laws) P12 D₃.Y *
            (jMat D₁ D₂ ⊗ₖ (1 : Matrix (X × D₃.Y) (X × D₃.Y) ℂ))) *
          ((D₁.W ⊗ₖ D₂.W) ⊗ₖ D₃.W) := by
        simp only [Matrix.mul_assoc]
        rw [L]
        simp only [← Matrix.mul_assoc]
        rw [A]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × (D₂.Y × D₃.Y)) (D₁.Y × (D₂.Y × D₃.Y)) ℂ)) *
          (Record.jt (refRegAlgebra laws) D₁.recPass (D₂.Y × D₃.Y) *
            ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ jMat D₂ D₃) *
            (ofEquiv (Equiv.prodAssoc (X × D₁.Y) (X × D₂.Y) (X × D₃.Y)) *
              ((D₁.W ⊗ₖ D₂.W) ⊗ₖ D₃.W))) := by
        rw [key]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × (D₂.Y × D₃.Y)) (D₁.Y × (D₂.Y × D₃.Y)) ℂ)) *
          (Record.jt (refRegAlgebra laws) D₁.recPass (D₂.Y × D₃.Y) *
            ((((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ jMat D₂ D₃) * (D₁.W ⊗ₖ (D₂.W ⊗ₖ D₃.W))) *
              ofEquiv (Equiv.prodAssoc (Fin r × D₁.Y) (Fin r × D₂.Y) (Fin r × D₃.Y)))) := by
        rw [S]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← R]
        simp only [Matrix.mul_assoc]

/-- **Lemma 13.19: the opened tensor comparison is coherent with the associator**:
`(Φ₁₂ ▷ F(Y₃)) ≫ Φ₁₂,₃ ≫ F(a⁻¹) = α ≫ (F(Y₁) ◁ Φ₂₃) ≫ Φ₁,₂₃` for the associator `a` of the
carriers. -/
theorem tensorIso_assoc
    (hA : PassNatural (tensor (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3)
      (tensor D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23)
      (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y)ᴴ) :
    ((tensorIso D₁ D₂ c12 hc12 pm12 ps12).hom ▷ D₃.letter) ≫
        (tensorIso (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3).hom ≫
        openedHom _ hA =
      (α_ D₁.letter D₂.letter D₃.letter).hom ≫
        (D₁.letter ◁ (tensorIso D₂ D₃ c23 hc23 pm23 ps23).hom) ≫
        (tensorIso D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23).hom :=
  BimCat.assoc_homOfBalanced
    (tensorMapB D₁ D₂ c12 hc12 pm12 ps12) (tensorMap_hbal D₁ D₂ c12 hc12 pm12 ps12)
    (tensorMap_hl D₁ D₂ c12 hc12 pm12 ps12) (tensorMap_hr D₁ D₂ c12 hc12 pm12 ps12)
    (tensorMapB (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3)
    (tensorMap_hbal (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3)
    (tensorMap_hl (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3)
    (tensorMap_hr (tensor D₁ D₂ c12 hc12 pm12 ps12) D₃ c12_3 hc12_3 pm12_3 ps12_3)
    (tensorMapB D₂ D₃ c23 hc23 pm23 ps23) (tensorMap_hbal D₂ D₃ c23 hc23 pm23 ps23)
    (tensorMap_hl D₂ D₃ c23 hc23 pm23 ps23) (tensorMap_hr D₂ D₃ c23 hc23 pm23 ps23)
    (tensorMapB D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23)
    (tensorMap_hbal D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23)
    (tensorMap_hl D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23)
    (tensorMap_hr D₁ (tensor D₂ D₃ c23 hc23 pm23 ps23) c1_23 hc1_23 pm1_23 ps1_23)
    (openedHom _ hA)
    (tensorMap_assoc D₁ D₂ D₃ c12 hc12 pm12 ps12 c23 hc23 pm23 ps23)

end Assoc

/-- Openings of equal matrices are equal. -/
theorem openedHom_eq_of_eq {D₁ D₂ : OpenedCarrierData laws std hV hp} {f g : Matrix D₂.Y D₁.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (hg : PassNatural D₁ D₂ g) (e : f = g) :
    openedHom f hf = openedHom g hg := by
  subst e; rfl

end OpenedCarrierData

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
  (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **Lemma 13.19 on a slot resolution: the tensor comparison is natural for the openings of
natural maps of carriers.** -/
theorem carrierTensorIso_natural {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype Y₁]
    [DecidableEq Y₁] [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]
    {P : F.Carrier X₁} {Q : F.Carrier Y₁} {P' : F.Carrier X₂} {Q' : F.Carrier Y₂}
    {f : Matrix X₂ X₁ ℂ} {g : Matrix Y₂ Y₁ ℂ}
    (hf : CodeFamily.Carrier.Hom P P' f) (hg : CodeFamily.Carrier.Hom Q Q' g)
    (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V' * V'ᴴ))
    (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V' * V'ᴴ))
    (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι)
      (V' * V'ᴴ))
    (pP' : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P' sort R.ι) (V' * V'ᴴ))
    (pQ' : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q' sort R.ι) (V' * V'ᴴ))
    (pP'Q' : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P'.tensor Q') sort R.ι)
      (V' * V'ᴴ)) :
    (carrierTensorIso R P Q hV' hp' pP pQ pPQ).hom ≫ carrierHom R hV' hp' (hf.kron hg) pPQ pP'Q' =
      (carrierHom R hV' hp' hf pP pP' ⊗ₘ carrierHom R hV' hp' hg pQ pQ') ≫
        (carrierTensorIso R P' Q' hV' hp' pP' pQ' pP'Q').hom :=
  OpenedCarrierData.tensorIso_natural _ _ _ _ _ _ _ _ (passNatural_of_hom R hV' hp' hf pP pP')
    (passNatural_of_hom R hV' hp' hg pQ pQ') (passNatural_of_hom R hV' hp' (hf.kron hg) pPQ pP'Q')

variable {X₁ X₂ X₃ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype X₃] [DecidableEq X₃] (P : F.Carrier X₁) (Q : F.Carrier X₂) (S : F.Carrier X₃)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V' * V'ᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V' * V'ᴴ))
  (pS : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass S sort R.ι) (V' * V'ᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι)
    (V' * V'ᴴ))
  (pQS : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor S) sort R.ι)
    (V' * V'ᴴ))
  (pPQ_S : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor S) sort R.ι) (V' * V'ᴴ))
  (pP_QS : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor S)) sort R.ι) (V' * V'ᴴ))

/-- **(for Lemma 21.5) on a slot resolution: the tensor comparison is coherent with the associator**,
`(Φ_(P,Q) ▷ F(S)) ≫ Φ_(PQ,S) ≫ F(a⁻¹) = α ≫ (F(P) ◁ Φ_(Q,S)) ≫ Φ_(P,QS)`. -/
theorem carrierTensorIso_assoc :
    ((carrierTensorIso R P Q hV' hp' pP pQ pPQ).hom ▷ (carrierData R S hV' hp' pS).letter) ≫
        (carrierTensorIso R (P.tensor Q) S hV' hp' pPQ pS pPQ_S).hom ≫
        carrierHom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS =
      (α_ (carrierData R P hV' hp' pP).letter (carrierData R Q hV' hp' pQ).letter
          (carrierData R S hV' hp' pS).letter).hom ≫
        ((carrierData R P hV' hp' pP).letter ◁ (carrierTensorIso R Q S hV' hp' pQ pS pQS).hom) ≫
        (carrierTensorIso R P (Q.tensor S) hV' hp' pP pQS pP_QS).hom :=
  OpenedCarrierData.tensorIso_assoc (carrierData R P hV' hp' pP) (carrierData R Q hV' hp' pQ)
    (carrierData R S hV' hp' pS) _ (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ
    _ (CodeFamily.compPass_tensor R Q S) (R.compPass_mul' _) pQS
    _ (CodeFamily.compPass_tensor R (P.tensor Q) S) (R.compPass_mul' _) pPQ_S
    _ (CodeFamily.compPass_tensor R P (Q.tensor S)) (R.compPass_mul' _) pP_QS
    (passNatural_of_hom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS)

/-- **The associativity square with the opened associator of the carriers**:
`α ≫ (F(P) ◁ Φ_(Q,S)) ≫ Φ_(P,QS) ≫ F(a) = (Φ_(P,Q) ▷ F(S)) ≫ Φ_(PQ,S)`. -/
theorem carrierTensorIso_assoc' :
    (α_ (carrierData R P hV' hp' pP).letter (carrierData R Q hV' hp' pQ).letter
          (carrierData R S hV' hp' pS).letter).hom ≫
        ((carrierData R P hV' hp' pP).letter ◁ (carrierTensorIso R Q S hV' hp' pQ pS pQS).hom) ≫
        (carrierTensorIso R P (Q.tensor S) hV' hp' pP pQS pP_QS).hom ≫
        carrierHom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S) pP_QS pPQ_S =
      ((carrierTensorIso R P Q hV' hp' pP pQ pPQ).hom ▷ (carrierData R S hV' hp' pS).letter) ≫
        (carrierTensorIso R (P.tensor Q) S hV' hp' pPQ pS pPQ_S).hom := by
  have e : carrierHom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S).adjoint pPQ_S pP_QS ≫
      carrierHom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S) pP_QS pPQ_S = 𝟙 _ := by
    exact (OpenedCarrierData.openedHom_comp _ _).trans
      ((OpenedCarrierData.openedHom_eq_of_eq _ _ assocMat_mul_conjTranspose).trans
        (OpenedCarrierData.openedHom_id _))
  have h' := congrArg
    (fun t => t ≫ carrierHom R hV' hp' (CodeFamily.Carrier.Hom.assoc P Q S) pP_QS pPQ_S)
    (carrierTensorIso_assoc R hV' hp' P Q S pP pQ pS pPQ pQS pPQ_S pP_QS)
  simp only [Category.assoc, e, Category.comp_id] at h'
  exact h'.symm

end Resolution

end SymPlGH.Evaluation.Odd.Fine
