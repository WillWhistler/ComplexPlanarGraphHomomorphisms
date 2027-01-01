module

public import SymPlGH.Decision.Even.Exist.BankVacua
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import SymPlGH.Even.Direct.Table.TableCatalogueBuild

/-!
# The products of the currents of the banks of the replay table

Lemma 14.20 (`R_12 R_12^* = I`, `R_12^* Z_h = X_(pi_2(h)) (x) Y_h`, and
`R_12(omega_1 (x) omega_2) = omega_12`, `R_12^* omega_12 = omega_1 (x) omega_2`; the products are natural for the
own and the opposite passages), read in the coordinates of the letters of the replay table and in `ℂ`. The placed
product of two currents of a bank is a nonzero multiple of `B₁₂ R₁₂ (B₁ ⊗ B₂)ᴴ`, `B` the comparisons of the letter
coordinates with the charts (`productReadL`, `productReadR`); divided by its scale it is the exact product
`labelProd`. It is natural for both strands (`labelProd_natural`) and carries the product of the canonical vacua to
the canonical vacuum of the product and back (`labelProd_vac`, `labelProd_adjVac`), by the vacuum laws of the chart
product (`chartProduct_vacuum`, `chartProduct_adjVacuum`) and the isometry of the comparisons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Even.Cert
open scoped BigOperators Matrix Kronecker

section Chart

variable {S₁ S₂ S₃ A : Type} [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype A] [DecidableEq A]
  [DecidableEq S₁] [DecidableEq S₂] [DecidableEq S₃]

/-- The Kronecker product of `B₁` and `B₂` applied to the basis vector at `(r, r)` is the product
    of their `r`-th columns. -/
theorem kronecker_mulVec_single (B₁ : Matrix S₁ A ℂ) (B₂ : Matrix S₂ A ℂ) (r : A) :
    (B₁ ⊗ₖ B₂) *ᵥ Pi.single (r, r) 1 = fun x => B₁ x.1 r * B₂ x.2 r := by
  funext x
  rw [Matrix.mulVec_single_one]
  rfl

/-- **The vacuum law of a product read through isometric comparisons.** -/
theorem chartProduct_vacuum (B₁ : Matrix S₁ A ℂ) (B₂ : Matrix S₂ A ℂ) (B₃ : Matrix S₃ A ℂ) (P : Matrix A (A × A) ℂ)
    (r : A) (h₁ : B₁ᴴ * B₁ = 1) (h₂ : B₂ᴴ * B₂ = 1) (hv : P *ᵥ Pi.single (r, r) 1 = Pi.single r 1) (z : S₃) :
    ∑ x₁ : S₁, ∑ x₂ : S₂, (B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) z (x₁, x₂) * (B₁ x₁ r * B₂ x₂ r) = B₃ z r := by
  have hk : (B₁ ⊗ₖ B₂)ᴴ * (B₁ ⊗ₖ B₂) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.one_kronecker_one]
  have e : ∑ x₁ : S₁, ∑ x₂ : S₂, (B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) z (x₁, x₂) * (B₁ x₁ r * B₂ x₂ r) =
      ((B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) *ᵥ ((B₁ ⊗ₖ B₂) *ᵥ Pi.single (r, r) 1)) z := by
    rw [kronecker_mulVec_single]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [e, Matrix.mulVec_mulVec, Matrix.mul_assoc, hk, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_single_one]
  rfl

/-- **The adjoint vacuum law of a product read through isometric comparisons.** -/
theorem chartProduct_adjVacuum (B₁ : Matrix S₁ A ℂ) (B₂ : Matrix S₂ A ℂ) (B₃ : Matrix S₃ A ℂ) (P : Matrix A (A × A) ℂ)
    (r : A) (h₃ : B₃ᴴ * B₃ = 1) (hav : Pᴴ *ᵥ Pi.single r 1 = Pi.single (r, r) 1) (x₁ : S₁) (x₂ : S₂) :
    ∑ z : S₃, star ((B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) z (x₁, x₂)) * B₃ z r = B₁ x₁ r * B₂ x₂ r := by
  have e : ∑ z : S₃, star ((B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) z (x₁, x₂)) * B₃ z r =
      ((B₃ * P * (B₁ ⊗ₖ B₂)ᴴ)ᴴ *ᵥ (B₃ *ᵥ Pi.single r 1)) (x₁, x₂) := by
    rw [Matrix.mulVec_single_one]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rfl
  rw [e, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, h₃, Matrix.mul_one, ← Matrix.mulVec_mulVec, hav, kronecker_mulVec_single]

/-- The vacuum law of a product in coordinates numbered by equivalences. -/
theorem chartProduct_vacuum' {d₁ d₂ : ℕ} (e₁ : Fin d₁ ≃ S₁) (e₂ : Fin d₂ ≃ S₂) (B₁ : Matrix S₁ A ℂ)
    (B₂ : Matrix S₂ A ℂ) (B₃ : Matrix S₃ A ℂ) (P : Matrix A (A × A) ℂ) (r : A) (h₁ : B₁ᴴ * B₁ = 1)
    (h₂ : B₂ᴴ * B₂ = 1) (hv : P *ᵥ Pi.single (r, r) 1 = Pi.single r 1) (z : S₃) :
    ∑ a : Fin d₁, ∑ b : Fin d₂, (B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) z (e₁ a, e₂ b) * (B₁ (e₁ a) r * B₂ (e₂ b) r) = B₃ z r := by
  rw [← chartProduct_vacuum B₁ B₂ B₃ P r h₁ h₂ hv z]
  exact Fintype.sum_equiv e₁ _ _ fun a => Fintype.sum_equiv e₂ _ _ fun b => rfl

/-- The adjoint vacuum law of a product in coordinates numbered by equivalences. -/
theorem chartProduct_adjVacuum' {d₃ : ℕ} (e₃ : Fin d₃ ≃ S₃) (B₁ : Matrix S₁ A ℂ) (B₂ : Matrix S₂ A ℂ)
    (B₃ : Matrix S₃ A ℂ) (P : Matrix A (A × A) ℂ) (r : A) (h₃ : B₃ᴴ * B₃ = 1)
    (hav : Pᴴ *ᵥ Pi.single r 1 = Pi.single (r, r) 1) (x₁ : S₁) (x₂ : S₂) :
    ∑ n : Fin d₃, star ((B₃ * P * (B₁ ⊗ₖ B₂)ᴴ) (e₃ n) (x₁, x₂)) * B₃ (e₃ n) r = B₁ x₁ r * B₂ x₂ r := by
  rw [← chartProduct_adjVacuum B₁ B₂ B₃ P r h₃ hav x₁ x₂]
  exact Fintype.sum_equiv e₃ _ _ fun n => rfl

end Chart

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-- The scale of the placed product of two currents of a bank, read in the letter coordinates. -/
def labelProdScale : (s : Bool) → TableBank DL DR s → TableBank DL DR s → ℂ
  | false, M₁, M₂ => E.productScaleL M₁ M₂
  | true, M₁, M₂ => E.productScaleR M₁ M₂

/-- The placed product of two currents of a bank, compressed to the letters. -/
def labelProdMap : (s : Bool) → TableBank DL DR s → TableBank DL DR s → List ℕ → List ℕ → E.K.K
  | false, M₁, M₂ => E.productMapL M₁ M₂
  | true, M₁, M₂ => E.productMapR M₁ M₂

/-- **The exact product of two currents of a bank** (Section 14): the placed product divided by its scale, a map from
`[(n₁, false), (n₂, false)]` to `[(n₁₂, false)]`. -/
def labelProd (s : Bool) (M₁ M₂ : TableBank DL DR s) (y x : List ℕ) : ℂ :=
  (labelProdScale E s M₁ M₂)⁻¹ * E.K.complexEmbedding (labelProdMap E s M₁ M₂ y x)

/-- The product map of two bank labels is natural for the passages. -/
theorem labelProdMap_natural : ∀ (s t : Bool) (M₁ M₂ : TableBank DL DR s),
    IsNaturalMap E.dim q (E.pass t) [(E.bankN s M₁, false), (E.bankN s M₂, false)]
      [(E.bankN s (E.tableProd s M₁ M₂), false)] (labelProdMap E s M₁ M₂)
  | false, t, M₁, M₂ => E.productMapL_natural t M₁ M₂
  | true, t, M₁, M₂ => E.productMapR_natural t M₁ M₂

/-- **The product of two currents is natural for both strands** (Section 14). -/
theorem labelProd_natural (s t : Bool) (M₁ M₂ : TableBank DL DR s) :
    IsNaturalMap E.dim q (tableBlocksC E t) [(E.bankN s M₁, false), (E.bankN s M₂, false)]
      [(E.bankN s (E.tableProd s M₁ M₂), false)] (labelProd E s M₁ M₂) :=
  IsNaturalMap.smul _ (IsNaturalMap.map E.K.complexEmbedding (labelProdMap_natural E s t M₁ M₂))

/-- The exact product of two currents of `Bank_L` in the coordinates of the charts. -/
theorem labelProd_readL (M₁ M₂ : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M₁)))
    (b : Fin (E.dim (E.bankN false M₂))) (n : Fin (E.dim (E.bankN false (E.tableProd false M₁ M₂)))) :
    labelProd E false M₁ M₂ [n.val] [a.val, b.val] =
      (E.bankBL (E.bankProductL M₁ M₂).output * (E.bankProductL M₁ M₂).product * (E.bankBL M₁ ⊗ₖ E.bankBL M₂)ᴴ)
        (E.coordEquiv (bankKey DL DR false (E.bankProductL M₁ M₂).output) n)
        (E.coordEquiv (bankKey DL DR false M₁) a, E.coordEquiv (bankKey DL DR false M₂) b) := by
  have ha : a.val < (E.letter (bankKey DL DR false M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR false M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR false (E.bankProductL M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  simp only [labelProd, labelProdMap, labelProdScale, EvenTableLetters.productMapL]
  rw [E.productReadL M₁ M₂ a.val b.val n.val ha hb hn, ← mul_assoc, inv_mul_cancel₀ (E.productScaleL_ne_zero M₁ M₂),
    one_mul]
  rfl

/-- The exact product of two currents of `Bank_R` in the coordinates of the charts. -/
theorem labelProd_readR (M₁ M₂ : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M₁)))
    (b : Fin (E.dim (E.bankN true M₂))) (n : Fin (E.dim (E.bankN true (E.tableProd true M₁ M₂)))) :
    labelProd E true M₁ M₂ [n.val] [a.val, b.val] =
      (E.bankBR (E.bankProductR M₁ M₂).output * (E.bankProductR M₁ M₂).product * (E.bankBR M₁ ⊗ₖ E.bankBR M₂)ᴴ)
        (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n)
        (E.coordEquiv (bankKey DL DR true M₁) a, E.coordEquiv (bankKey DL DR true M₂) b) := by
  have ha : a.val < (E.letter (bankKey DL DR true M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR true M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  simp only [labelProd, labelProdMap, labelProdScale, EvenTableLetters.productMapR]
  rw [E.productReadR M₁ M₂ a.val b.val n.val ha hb hn, ← mul_assoc, inv_mul_cancel₀ (E.productScaleR_ne_zero M₁ M₂),
    one_mul]
  rfl

/-- **The product carries the product of the canonical vacua to the canonical vacuum of the product**
(Lemma 14.20: `R_12(omega_1 (x) omega_2) = omega_12`). -/
theorem labelProd_vac : ∀ (s : Bool) (M₁ M₂ : TableBank DL DR s) (n : Fin (E.dim (E.bankN s (E.tableProd s M₁ M₂)))),
    ∑ a : Fin (E.dim (E.bankN s M₁)), ∑ b : Fin (E.dim (E.bankN s M₂)),
      labelProd E s M₁ M₂ [n.val] [a.val, b.val] * (canonVac E s M₁ a.val * canonVac E s M₂ b.val) =
        canonVac E s (E.tableProd s M₁ M₂) n.val
  | false, M₁, M₂, n => by
    simp only [labelProd_readL, canonVac_readL]
    exact chartProduct_vacuum' (E.coordEquiv _) (E.coordEquiv _) _ _ _ _ DL.root (E.bank_iso_l M₁) (E.bank_iso_l M₂)
      (E.bankProductL M₁ M₂).vacuum _
  | true, M₁, M₂, n => by
    simp only [labelProd_readR, canonVac_readR]
    exact chartProduct_vacuum' (E.coordEquiv _) (E.coordEquiv _) _ _ _ _ DR.root (E.bank_iso_r M₁) (E.bank_iso_r M₂)
      (E.bankProductR M₁ M₂).vacuum _

/-- **The adjoint of the product carries the canonical vacuum of the product to the product of the canonical vacua**
(Lemma 14.20: `R_12^* omega_12 = omega_1 (x) omega_2`). -/
theorem labelProd_adjVac : ∀ (s : Bool) (M₁ M₂ : TableBank DL DR s) (a : Fin (E.dim (E.bankN s M₁)))
    (b : Fin (E.dim (E.bankN s M₂))),
    ∑ n : Fin (E.dim (E.bankN s (E.tableProd s M₁ M₂))),
      star (labelProd E s M₁ M₂ [n.val] [a.val, b.val]) * canonVac E s (E.tableProd s M₁ M₂) n.val =
        canonVac E s M₁ a.val * canonVac E s M₂ b.val
  | false, M₁, M₂, a, b => by
    simp only [labelProd_readL, canonVac_readL]
    exact chartProduct_adjVacuum' (E.coordEquiv _) _ _ _ _ DL.root (E.bank_iso_l _) (E.bankProductL M₁ M₂).adjointVacuum _ _
  | true, M₁, M₂, a, b => by
    simp only [labelProd_readR, canonVac_readR]
    exact chartProduct_adjVacuum' (E.coordEquiv _) _ _ _ _ DR.root (E.bank_iso_r _) (E.bankProductR M₁ M₂).adjointVacuum _ _

end SymPlGH.Decision.Even.Exist
