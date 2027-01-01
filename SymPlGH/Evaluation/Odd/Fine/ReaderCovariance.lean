module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorNat
public import SymPlGH.Even.Direct.TransportSquares
public import SymPlGH.Even.Record.OpenedActionReader

/-!
# The opened readers are covariant under the opened exchanges (Lemmas 13.19 and 15.16)

Lemma 15.16 (the opened readers are covariant at the same position under
`F(R)` and every `F(c_(D,Y))`), Lemma 13.19 (opened points; the
tensorator `u ⊗ (k ⊗ z) ↦ (u k) ⊗ z`; the tensor rule).

At the regular range, for the multiplication map `J : F(Z) ⊗ F(A) → F(Z ⊗ A)` through the passage of
`Z`:

* `jt_natural_left`: an endomorphism of the first factor commuting with the transported right
  multiplications passes `J`;
* `jt_mul_kron_rightMul`: `J (1 ⊗ (R(h) ⊗ ρ)) = (c⁻¹ (1 ⊗ R(h)) c ⊗ ρ) J`, the right action being
  antimultiplicative (`passRightAct_mul_single`);
* `passRightAct_slotImage`: the right action of a slot image through `Z` is
  `∑ₓ' R(γ eₓ') ⊗ (c_D)_(x x')^*` when the slot embedding passes `Z` by the code passage `c_D`;
* `exch_passedReader`: an exchange `E` natural for a code reader carries the passed reader to the reader,
  the blocks of `c_D` forming a magic array;
* `exch_jt_reader`: the reader `Θ = ∑ₓ R(γ eₓ) ⊗ ρₓ` satisfies `(1 ⊗ E) J (1 ⊗ Θ) = (Θ ⊗ 1)(1 ⊗ E) J`.

Compressed to a component (`OpenedCarrierData.tensorMap_first`, `exch_tensorMap_second`) and read
through the tensor comparisons, the compression of `Θ` is natural for the opened exchange
`F(Z) ⊗ F(A) ≅ F(Z ⊗ A) → F(A ⊗ Z) ≅ F(A) ⊗ F(Z)` (`OpenedCarrierData.tensorIso_exch_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- `Θ ⊗ 1_Z` on `X × (Y × Z)`. -/
def kronRight (Θ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ :=
  Matrix.of fun p q => Θ (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- **An endomorphism commuting with the transported right multiplications passes the
multiplication map on the first factor.** -/
theorem jt_natural_left (P : Record.RefPassage X Y ℂ) (Θ : Matrix (X × Y) (X × Y) ℂ)
    (hΘ : ∀ z, Θ * Record.passRightAct (refRegAlgebra laws) P z =
      Record.passRightAct (refRegAlgebra laws) P z * Θ) :
    Record.jt (refRegAlgebra laws) P Z * (Θ ⊗ₖ (1 : Matrix (X × Z) (X × Z) ℂ)) =
      kronRight (Z := Z) Θ * Record.jt (refRegAlgebra laws) P Z := by
  ext ⟨i, w, w'⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  have h := congrFun (congrFun (hΘ (Pi.single t 1)) (i, w)) (a, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Record.jt, kronRight, of_apply] at h ⊢
  simp only [ite_mul, mul_ite, mul_one, zero_mul, mul_zero, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  by_cases hw : w' = x'
  · subst hw
    simp only [ite_true]
    exact h.symm
  · simp [hw]


section Action

variable {G : Type} [Fintype G] [DecidableEq G] {Y' W : Type} [Fintype Y'] [DecidableEq Y']
  [Fintype W] [DecidableEq W]

/-- Right multiplications reverse products: `R(h) R(e_t) = ∑ R(h)(t₂, t) R(e_t₂)`. -/
theorem rightMulR_mul_single (A : Record.RegAlgebra G ℂ) (hA : A.Assoc) (h : G → ℂ) (t : G) :
    Record.rightMulR A h * Record.rightMulR A (Pi.single t 1) =
      ∑ t₂, Record.rightMulR A h t₂ t • Record.rightMulR A (Pi.single t₂ 1) := by
  ext i a
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Record.rightMulR_single]
  simp only [Record.rightMulR, Matrix.of_apply, Finset.sum_mul]
  calc ∑ b, ∑ s, A.mul i (b, s) * h s * A.mul b (a, t)
      = ∑ s, (∑ b, A.mul i (b, s) * A.mul b (a, t)) * h s := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ t₂, A.mul i (a, t₂) * A.mul t₂ (t, s)) * h s := by
        simp only [hA i a t]
    _ = _ := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The transported right action reverses products. -/
theorem passRightAct_mul_single (A : Record.RegAlgebra G ℂ) (hA : A.Assoc) (P : Record.RefPassage G Y' ℂ)
    (h : G → ℂ) (t : G) :
    Record.passRightAct A P h * Record.passRightAct A P (Pi.single t 1) =
      ∑ t₂, Record.rightMulR A h t₂ t • Record.passRightAct A P (Pi.single t₂ 1) := by
  unfold Record.passRightAct
  have e : P.cinv * ((1 : Matrix Y' Y' ℂ) ⊗ₖ Record.rightMulR A h) * P.c *
      (P.cinv * ((1 : Matrix Y' Y' ℂ) ⊗ₖ Record.rightMulR A (Pi.single t 1)) * P.c) =
      P.cinv * ((1 : Matrix Y' Y' ℂ) ⊗ₖ (Record.rightMulR A h * Record.rightMulR A (Pi.single t 1))) *
        P.c := by
    rw [← Matrix.one_mul (1 : Matrix Y' Y' ℂ), mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul]
  rw [e, rightMulR_mul_single A hA, Record.kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The multiplication map carries a right multiplication tensored with a matrix on the second
factor to the transported right action** (in the proof of Lemma 15.16): with the right action
antimultiplicative, `J (1 ⊗ (R(h) ⊗ ρ)) = (c⁻¹ (1 ⊗ R(h)) c ⊗ ρ) J`. -/
theorem jt_mul_kron_rightMul (A : Record.RegAlgebra G ℂ) (hA : A.Assoc) (P : Record.RefPassage G Y' ℂ)
    (h : G → ℂ) (ρ : Matrix W W ℂ) :
    Record.jt A P W * ((1 : Matrix (G × Y') (G × Y') ℂ) ⊗ₖ (Record.rightMulR A h ⊗ₖ ρ)) =
      SymPlGH.Record.Direct.firstTensor (Record.passRightAct A P h) ρ * Record.jt A P W := by
  ext ⟨i, w, w'⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  have key := congrFun (congrFun (passRightAct_mul_single A hA P h t) (i, w)) (a, x)
  rw [Matrix.mul_apply, Matrix.sum_apply] at key
  simp only [Matrix.smul_apply, smul_eq_mul] at key
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Record.jt,
    SymPlGH.Record.Direct.firstTensor, of_apply]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  rw [Fintype.sum_prod_type] at key
  calc _ = (∑ t₂, Record.rightMulR A h t₂ t * Record.passRightAct A P (Pi.single t₂ 1) (i, w) (a, x)) *
        ρ w' x' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [← key, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The right action of a slot image through the passage of a strand** (in the proof of
Lemmas 13.19 and 15.16): when the slot embedding `γ` passes the strand by the code passage
`c_D`, `c⁻¹ (1 ⊗ R(γ eₓ)) c = ∑ₓ' R(γ eₓ') ⊗ (c_D)_(x x')^*`. -/
theorem passRightAct_slotImage {X : Type} [Fintype X] [DecidableEq X] (A : Record.RegAlgebra G ℂ)
    (P : Record.RefPassage G Y' ℂ)
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * A.mul u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', A.mul t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (γ : Matrix G X ℂ) {cD : Matrix (Y' × X) (X × Y') ℂ} (invD : cD * cDᴴ = 1)
    (passes : P.c * (γ ⊗ₖ (1 : Matrix Y' Y' ℂ)) = ((1 : Matrix Y' Y' ℂ) ⊗ₖ γ) * cD) (x : X) :
    Record.passRightAct A P (fun t => γ t x) =
      ∑ x', Record.rightMulR A (fun t => γ t x') ⊗ₖ (passageBlock cD x x')ᴴ := by
  have e := (rightActM_eq_conj A.mul P.c P.cinv P.cinv_c hcm (fun t => γ t x)).symm
  exact e.trans (SymPlGH.Record.Direct.rightActM_slotImage A.mul γ P.cinv_c invD passes x)

end Action

section Exchange

variable {U X W : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- **The exchange carries the passed code reader to the code reader** (in the proof of Lemma 15.16): if the
exchange `E` of `U` past `W` is natural for the reader `ρ` of a code whose passage `c_D` through `U`
has blocks forming a magic array, then `E (∑ₓ (c_D)_(x x')^* ⊗ ρₓ) = (ρₓ' ⊗ 1) E`. -/
theorem exch_passedReader (E : Matrix (W × U) (U × W) ℂ) (cD : Matrix (U × X) (X × U) ℂ)
    (ρ : X → Matrix W W ℂ) (mag : CheckerboardBlockProjections cD)
    (bl : ∀ a c x, passageBlock E a c * ρ x =
      ∑ b, ∑ x', passageBlock cDᴴ b c x' x • (ρ x' * passageBlock E a b)) (x' : X) :
    E * (∑ x, (passageBlock cD x x')ᴴ ⊗ₖ ρ x) = (ρ x' ⊗ₖ (1 : Matrix U U ℂ)) * E := by
  have herm : ∀ x z, (passageBlock cD x z)ᴴ = passageBlock cD x z := fun x z => mag.hermitian x z
  have blk : ∀ b c' x'' x, passageBlock cDᴴ b c' x'' x = passageBlock cD x x'' b c' := by
    intro b c' x'' x
    rw [← herm x x'']
    simp [passageBlock, conjTranspose_apply]
  have S : ∀ x'' b c, ∑ x, ∑ c', passageBlock cD x x' c' c * passageBlock cD x x'' b c' =
      if x'' = x' then (if b = c then (1 : ℂ) else 0) else 0 := by
    intro x'' b c
    have e : ∀ x, ∑ c', passageBlock cD x x' c' c * passageBlock cD x x'' b c' =
        (passageBlock cD x x'' * passageBlock cD x x') b c := by
      intro x; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [e, mag.rowProduct]
    by_cases hx : x'' = x'
    · subst hx
      simp only [ite_true]
      have hc := congrFun (congrFun (mag.columnSum x'') b) c
      rw [Matrix.sum_apply] at hc
      rw [hc, Matrix.one_apply]
    · simp [hx]
  ext ⟨u, a⟩ ⟨c, w⟩
  have R : ((ρ x' ⊗ₖ (1 : Matrix U U ℂ)) * E) (u, a) (c, w) = (ρ x' * passageBlock E a c) u w := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u'' _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [kroneckerMap_apply, passageBlock]
    · intro b _ hb; simp [kroneckerMap_apply, Ne.symm hb]
    · simp
  have L : (E * (∑ x, (passageBlock cD x x')ᴴ ⊗ₖ ρ x)) (u, a) (c, w) =
      ∑ x, ∑ c', passageBlock cD x x' c' c * (passageBlock E a c' * ρ x) u w := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, kroneckerMap_apply, herm, Finset.mul_sum, Matrix.mul_apply]
    simp only [passageBlock, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun z => (z.2.2, z.1, z.2.1), fun z => (z.2.1, z.2.2, z.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [L, R]
  simp only [bl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blk, Finset.mul_sum]
  calc ∑ x, ∑ c', ∑ b, ∑ x'', passageBlock cD x x' c' c *
        (passageBlock cD x x'' b c' * (ρ x'' * passageBlock E a b) u w)
      = ∑ x'', ∑ b, (∑ x, ∑ c', passageBlock cD x x' c' c * passageBlock cD x x'' b c') *
          (ρ x'' * passageBlock E a b) u w := by
        simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun z => (z.2.2.2, z.2.2.1, z.1, z.2.1),
          fun z => (z.2.2.1, z.2.2.2, z.2.1, z.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [S, ite_mul, one_mul, zero_mul]
        simp

end Exchange

section Covariance

open SymPlGH.Record.Direct SymPlGH.Even.Record

variable {G Y' X W : Type} [Fintype G] [DecidableEq G] [Fintype Y'] [DecidableEq Y'] [Fintype X]
  [DecidableEq X] [Fintype W] [DecidableEq W]

/-- **The opened reader is covariant under the exchange at the regular range** (Lemma 15.16): for
the multiplication map `J` through the passage of the strand
`Y'`, the exchange `E` of `Y'` past the strand `W` and the reader `Θ = ∑ₓ R(γ eₓ) ⊗ ρₓ` of the code of
`W` at a slot, `(1 ⊗ E) J (1 ⊗ Θ) = (Θ ⊗ 1)(1 ⊗ E) J`. -/
theorem exch_jt_reader (A : Record.RegAlgebra G ℂ) (hA : A.Assoc) (P : Record.RefPassage G Y' ℂ)
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * A.mul u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', A.mul t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (γ : Matrix G X ℂ) {cD : Matrix (Y' × X) (X × Y') ℂ} (invD : cD * cDᴴ = 1)
    (passes : P.c * (γ ⊗ₖ (1 : Matrix Y' Y' ℂ)) = ((1 : Matrix Y' Y' ℂ) ⊗ₖ γ) * cD)
    (mag : CheckerboardBlockProjections cD) (E : Matrix (W × Y') (Y' × W) ℂ) (ρ : X → Matrix W W ℂ)
    (bl : ∀ a c x, passageBlock E a c * ρ x =
      ∑ b, ∑ x', passageBlock cDᴴ b c x' x • (ρ x' * passageBlock E a b)) :
    ((1 : Matrix G G ℂ) ⊗ₖ E) * Record.jt A P W *
        ((1 : Matrix (G × Y') (G × Y') ℂ) ⊗ₖ actionReader A.mul (fun x t => γ t x) ρ) =
      firstTensor (actionReader A.mul (fun x t => γ t x) ρ) (1 : Matrix Y' Y' ℂ) *
        (((1 : Matrix G G ℂ) ⊗ₖ E) * Record.jt A P W) := by
  set N : X → Matrix (Y' × W) (Y' × W) ℂ := fun x' => ∑ x, (passageBlock cD x x')ᴴ ⊗ₖ ρ x
  have hJ : Record.jt A P W *
      ((1 : Matrix (G × Y') (G × Y') ℂ) ⊗ₖ actionReader A.mul (fun x t => γ t x) ρ) =
      (∑ x', Record.rightMulR A (fun t => γ t x') ⊗ₖ N x') * Record.jt A P W := by
    have e1 : ∀ x, Record.jt A P W * ((1 : Matrix (G × Y') (G × Y') ℂ) ⊗ₖ
        (Record.rightMulR A (fun t => γ t x) ⊗ₖ ρ x)) =
        (∑ x', Record.rightMulR A (fun t => γ t x') ⊗ₖ ((passageBlock cD x x')ᴴ ⊗ₖ ρ x)) *
          Record.jt A P W := by
      intro x
      rw [jt_mul_kron_rightMul A hA P, passRightAct_slotImage A P hcm γ invD passes x, firstTensor_sum]
      simp only [firstTensor_kron]
    unfold actionReader
    rw [Record.kronecker_sum', Matrix.mul_sum]
    simp only [N, Record.kronecker_sum', Matrix.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.sum_mul]
    exact e1 x
  have hE : ∀ x', ((1 : Matrix G G ℂ) ⊗ₖ E) * (Record.rightMulR A (fun t => γ t x') ⊗ₖ N x') =
      (Record.rightMulR A (fun t => γ t x') ⊗ₖ (ρ x' ⊗ₖ (1 : Matrix Y' Y' ℂ))) *
        ((1 : Matrix G G ℂ) ⊗ₖ E) := by
    intro x'
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      exch_passedReader E cD ρ mag bl x']
  have hF : firstTensor (actionReader A.mul (fun x t => γ t x) ρ) (1 : Matrix Y' Y' ℂ) =
      ∑ x', Record.rightMulR A (fun t => γ t x') ⊗ₖ (ρ x' ⊗ₖ (1 : Matrix Y' Y' ℂ)) := by
    unfold actionReader
    rw [firstTensor_sum]
    simp only [firstTensor_kron]
    rfl
  rw [Matrix.mul_assoc, hJ, ← Matrix.mul_assoc, Matrix.mul_sum, hF, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [hE, Matrix.mul_assoc]

end Covariance

section Compressed

open CategoryTheory MonoidalCategory SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Chains

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- The coordinates of the component on the second factor absorb an endomorphism passing the
projection of the component. -/
theorem kronW_second (Θ : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * Θ) :
    (D₁.W ⊗ₖ D₂.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W)) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ) * (D₁.W ⊗ₖ D₂.W) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W_proj, ← hΘ, Matrix.mul_assoc, proj_W]

/-- For a matrix `Θ` commuting with the range projection of `V` tensored with the identity, the
    tensor of the isometries `W` carries the compression of `Θ` in the first factor back to `Θ` in
    the first factor. -/
theorem kronW_first (Θ : Matrix (X × D₁.Y) (X × D₁.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * Θ) :
    (D₁.W ⊗ₖ D₂.W) * ((D₁.Wᴴ * Θ * D₁.W) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      (Θ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) * (D₁.W ⊗ₖ D₂.W) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W_proj, ← hΘ, Matrix.mul_assoc, proj_W]

/-- The compression `Θ̂ = (Vᴴ ⊗ 1)(Θ ⊗ 1)(V ⊗ 1)` of an endomorphism on the first factor. -/
abbrev hatFirst (Θ : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) :
    Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × (D₁.Y × D₂.Y)) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * firstTensor Θ (1 : Matrix D₂.Y D₂.Y ℂ) *
    (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))

/-- **The comparison carries an endomorphism of the first factor to its compression** (Lemma 13.19). -/
theorem tensorMap_first (Θ : Matrix (X × D₁.Y) (X × D₁.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * Θ)
    (hJ : jMat D₁ D₂ * (Θ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
      firstTensor Θ (1 : Matrix D₂.Y D₂.Y ℂ) * jMat D₁ D₂) :
    tensorMap D₁ D₂ * ((D₁.Wᴴ * Θ * D₁.W) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      hatFirst D₁ D₂ Θ * tensorMap D₁ D₂ := by
  have e : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  unfold tensorMap
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        ((D₁.Wᴴ * Θ * D₁.W) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          (jMat D₁ D₂ * (Θ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ))) * (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), kronW_first D₁ D₂ Θ hΘ]
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * firstTensor Θ (1 : Matrix D₂.Y D₂.Y ℂ) *
          (((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) := by
        rw [hJ, jMat_W]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← e]; simp only [Matrix.mul_assoc]

/-- **The comparison carries the exchange after an endomorphism of the second factor to the
compression after the exchange** (Lemma 13.19). -/
theorem exch_tensorMap_second (Θ : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * Θ)
    (E : Matrix (D₂.Y × D₁.Y) (D₁.Y × D₂.Y) ℂ)
    (hE : ((1 : Matrix X X ℂ) ⊗ₖ E) * jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ) =
      firstTensor Θ (1 : Matrix D₁.Y D₁.Y ℂ) * (((1 : Matrix X X ℂ) ⊗ₖ E) * jMat D₁ D₂)) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) * tensorMap D₁ D₂ *
        ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) * firstTensor Θ (1 : Matrix D₁.Y D₁.Y ℂ) *
        (V ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) *
        (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) * tensorMap D₁ D₂) := by
  have c1 : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ E) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have c2 : ((1 : Matrix X X ℂ) ⊗ₖ E) * ((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      ((V * Vᴴ) ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ E) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e : (V ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  unfold tensorMap
  calc ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) *
        ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) *
        ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ E) * jMat D₁ D₂ *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ)) * (D₁.W ⊗ₖ D₂.W) := by
        have k := kronW_second D₁ D₂ Θ hΘ
        calc _ = ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) *
              (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * ((D₁.W ⊗ₖ D₂.W) *
              ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ (D₂.Wᴴ * Θ * D₂.W))) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [k, c1]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) * firstTensor Θ (1 : Matrix D₁.Y D₁.Y ℂ) *
          (((1 : Matrix X X ℂ) ⊗ₖ E) * (((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
            jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W))) := by
        rw [hE, jMat_W]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ E), ← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ E), c2,
          ← e]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Vᴴ ⊗ₖ (1 : Matrix (D₂.Y × D₁.Y) (D₂.Y × D₁.Y) ℂ)) ((1 : Matrix X X ℂ) ⊗ₖ E),
          ← c1]
        simp only [Matrix.mul_assoc]

/-- The compression `Θ̂` on the coordinates of the opened tensor carrier. -/
abbrev hatB (D₁ D₂ : OpenedCarrierData laws std hV hp) (Θ : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) (c₃ hc passMul pass) :
    Matrix (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι ℂ :=
  hatFirst D₁ D₂ Θ

/-- **Lemma 15.16 at a component, in the balanced word category over the corner**: a compressed
endomorphism `π` of the second opening, natural at the regular range for the exchange `E` and for the
multiplication maps, is natural for the opened exchange
`F(Z) ⊗ F(A) ≅ F(Z ⊗ A) → F(A ⊗ Z) ≅ F(A) ⊗ F(Z)`. -/
theorem tensorIso_exch_natural (D₁ D₂ : OpenedCarrierData laws std hV hp) (c₃ hc passMul pass)
    (c₃' hc' passMul' pass') (π : D₂.letter ⟶ D₂.letter)
    (g : (tensor D₁ D₂ c₃ hc passMul pass).letter ⟶ (tensor D₂ D₁ c₃' hc' passMul' pass').letter)
    (Θ : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)
    (hΘ : Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * Θ)
    (hJ : jMat D₂ D₁ * (Θ ⊗ₖ (1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ)) =
      firstTensor Θ (1 : Matrix D₁.Y D₁.Y ℂ) * jMat D₂ D₁)
    (E : Matrix (D₂.Y × D₁.Y) (D₁.Y × D₂.Y) ℂ)
    (hE : ((1 : Matrix X X ℂ) ⊗ₖ E) * jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Θ) =
      firstTensor Θ (1 : Matrix D₁.Y D₁.Y ℂ) * (((1 : Matrix X X ℂ) ⊗ₖ E) * jMat D₁ D₂))
    (hπ : BimCat.mat π = D₂.Wᴴ * Θ * D₂.W)
    (hg : BimCat.mat g = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ E) :
    (D₁.letter ◁ π) ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ g ≫
        (tensorIso D₂ D₁ c₃' hc' passMul' pass').inv =
      ((tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ g ≫ (tensorIso D₂ D₁ c₃' hc' passMul' pass').inv) ≫
        (π ▷ D₁.letter) := by
  have hb1 : tensorMapB D₁ D₂ c₃ hc passMul pass *
      ((BimCat.bc D₁.letter D₂.letter).E * (BimCat.bc D₁.letter D₂.letter).Eᴴ) =
      tensorMapB D₁ D₂ c₃ hc passMul pass := by
    rw [(BimCat.bc D₁.letter D₂.letter).range]
    exact (D₁.letter.bim).mul_balancing_of_balanced D₂.letter.bim
      (cornerRefFrobenius hV).toSeparability _ (tensorMap_hbal D₁ D₂ c₃ hc passMul pass)
  have hb2 : tensorMapB D₂ D₁ c₃' hc' passMul' pass' *
      ((BimCat.bc D₂.letter D₁.letter).E * (BimCat.bc D₂.letter D₁.letter).Eᴴ) =
      tensorMapB D₂ D₁ c₃' hc' passMul' pass' := by
    rw [(BimCat.bc D₂.letter D₁.letter).range]
    exact (D₂.letter.bim).mul_balancing_of_balanced D₁.letter.bim
      (cornerRefFrobenius hV).toSeparability _ (tensorMap_hbal D₂ D₁ c₃' hc' passMul' pass')
  have hRk : tensorMapB D₂ D₁ c₃' hc' passMul' pass' *
      (BimCat.mat π ⊗ₖ (1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ)) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' * tensorMapB D₂ D₁ c₃' hc' passMul' pass' := by
    rw [hπ]
    exact tensorMap_first D₂ D₁ Θ hΘ hJ
  have hLk : BimCat.mat g * tensorMapB D₁ D₂ c₃ hc passMul pass *
      ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' *
        (BimCat.mat g * tensorMapB D₁ D₂ c₃ hc passMul pass) := by
    rw [hπ, hg]
    exact exch_tensorMap_second D₁ D₂ Θ hΘ E hE
  have hR₀ : tensorMapB D₂ D₁ c₃' hc' passMul' pass' * (BimCat.bc D₂.letter D₁.letter).E *
      ((BimCat.bc D₂.letter D₁.letter).Eᴴ *
        (BimCat.mat π ⊗ₖ (1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ)) * (BimCat.bc D₂.letter D₁.letter).E) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' *
        (tensorMapB D₂ D₁ c₃' hc' passMul' pass' * (BimCat.bc D₂.letter D₁.letter).E) := by
    calc _ = tensorMapB D₂ D₁ c₃' hc' passMul' pass' *
          ((BimCat.bc D₂.letter D₁.letter).E * (BimCat.bc D₂.letter D₁.letter).Eᴴ) *
          (BimCat.mat π ⊗ₖ (1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ)) *
          (BimCat.bc D₂.letter D₁.letter).E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb2, hRk, Matrix.mul_assoc]
  have hR : BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').hom * BimCat.mat (π ▷ D₁.letter) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' * BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').hom :=
    hR₀
  have hL₀ : BimCat.mat g * (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E) *
      ((BimCat.bc D₁.letter D₂.letter).Eᴴ *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) * (BimCat.bc D₁.letter D₂.letter).E) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' *
        (BimCat.mat g * (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)) := by
    calc _ = BimCat.mat g * tensorMapB D₁ D₂ c₃ hc passMul pass *
          ((BimCat.bc D₁.letter D₂.letter).E * (BimCat.bc D₁.letter D₂.letter).Eᴴ) *
          ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ BimCat.mat π) *
          (BimCat.bc D₁.letter D₂.letter).E := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_assoc (BimCat.mat g), hb1, ← Matrix.mul_assoc, hLk, Matrix.mul_assoc,
          Matrix.mul_assoc (BimCat.mat g)]
        exact (Matrix.mul_assoc _ _ _).symm
  have hL : BimCat.mat g * BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom *
      BimCat.mat (D₁.letter ◁ π) =
      hatB D₂ D₁ Θ c₃' hc' passMul' pass' *
        (BimCat.mat g * BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom) :=
    hL₀
  have e₁ := congrArg BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').hom_inv_id
  have e₂ := congrArg BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').inv_hom_id
  rw [BimCat.mat_comp, BimCat.mat_id] at e₁ e₂
  set Q := BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').inv
  set P₂ := BimCat.mat (tensorIso D₂ D₁ c₃' hc' passMul' pass').hom
  set H := hatB D₂ D₁ Θ c₃' hc' passMul' pass'
  have hQ : BimCat.mat (π ▷ D₁.letter) * Q = Q * H := by
    calc BimCat.mat (π ▷ D₁.letter) * Q = Q * P₂ * BimCat.mat (π ▷ D₁.letter) * Q := by
          rw [e₁, Matrix.one_mul]
      _ = Q * (P₂ * BimCat.mat (π ▷ D₁.letter)) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * H * (P₂ * Q) := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = Q * H := by rw [e₂, Matrix.mul_one]
  apply BimCat.mat_injective
  simp only [BimCat.mat_comp]
  calc _ = Q * (BimCat.mat g * BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom *
          BimCat.mat (D₁.letter ◁ π)) := by simp only [Matrix.mul_assoc]; rfl
    _ = Q * H * (BimCat.mat g * BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom) := by
        rw [hL, Matrix.mul_assoc]
    _ = _ := by rw [← hQ]; simp only [Matrix.mul_assoc]; rfl

end OpenedCarrierData

end Compressed

end SymPlGH.Evaluation.Odd.Fine
