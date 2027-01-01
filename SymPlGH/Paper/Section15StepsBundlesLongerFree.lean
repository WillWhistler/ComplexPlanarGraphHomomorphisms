module

public import SymPlGH.Paper.Section15StepsBundlesPairFirstPass

/-!
# Section 15.11, Lemma 15.56 (c) on the free modules: the lift over the longer lists passes a string as the bundle does

For the lift `X^♮'` of an object over `𝒪 ⊗ ℛ` (Lemma 15.56), `ℛ` a list algebra of further numbers whose product is that
of functions, read on the free modules `X^♮' ⊗_{𝒪⊗ℛ} ((𝒪 ⊗ ℛ) ⊗ T) = (X̲ ⊗ ℛ) ⊗ T` and
`((𝒪 ⊗ ℛ) ⊗ T) ⊗_{𝒪⊗ℛ} X^♮' = T ⊗ (X̲ ⊗ ℛ)`, the passage through a string `T` of legs is the passage `R̲_{X,T}` of the
bundle beside `ℛ`, the further list first carried past `T`:

  `freeLA^* R_{X^♮',T} freeRA = (R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})`

(proof of Lemma 15.57).

* `frameProd_single_of_copying`, `listRight_single_of_copying`: the points of `ℛ` are orthogonal idempotents;
* `longPassIn_one_unitIns`, `longPhi_mul_unitIns`: the source comparison on `(x ⊗ r) ⊗ (𝟙 ⊗ t)`;
* `longerPass_free_of_passage`: the statement for any passage over `𝒪 ⊗ ℛ` beside the identity of `ℛ`;
* `bundleLonger_pass_free`: the statement for the lift of a bundle over `𝒪 ⊗ ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Copying

variable {F : CodeFamily Bool} {P : ℕ} (t : Fin P → Bool)
  (hm : ∀ z x y : F.Tup t, F.frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0)

include hm in
/-- **The points of a list algebra with the copying product are orthogonal idempotents.** -/
theorem frameProd_single_of_copying (g h : F.Tup t) :
    F.frameProd t (Pi.single g 1) (Pi.single h 1) = if g = h then Pi.single g 1 else 0 := by
  funext z
  simp only [CodeFamily.frameProd, hm, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases hg : g = h
  · subst hg
    by_cases hz : z = g
    · subst hz; simp
    · simp [hz, Ne.symm hz]
  · by_cases hz : z = g
    · subst hz; simp [hg, Ne.symm hg]
    · simp [hz, hg, Ne.symm hz]

include hm in
/-- **With the copying product the right multiplication is diagonal.** -/
theorem listRight_single_of_copying (ρ : F.Tup t) :
    listRight F t (Pi.single ρ 1) = Matrix.diagonal (Pi.single ρ 1) := by
  ext k' k
  simp only [listRight, rightMulM, Matrix.of_apply, hm, Matrix.diagonal_apply, Pi.single_apply]
  by_cases h : k = k'
  · subst h; simp [Finset.sum_ite_eq', eq_comm]
  · simp [h, Ne.symm h]

end Copying

theorem sum4_longerFree {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ c, ∑ a, f a b c d = ∑ p : B × D × C × A, f p.2.2.2 p.1 p.2.2.1 p.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2, p.2.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.1, p.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

section Source

variable {F : CodeFamily Bool} {Pn : ℕ} (t : Fin Pn → Bool) {U U' V T : Type} [Fintype U] [DecidableEq U]
  [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- **The source comparison on `(x ⊗ r) ⊗ u'`**, for `Γ u' = u ⊗ 𝟙` and a product with a unit on the right: the
further list `r` of the object passes `u` by `Φ`, and the unit of the string is absorbed. -/
theorem longPassIn_one_unitIns (Γ : Matrix (U × F.Tup t) U' ℂ) (Φ : Matrix (U × F.Tup t) (F.Tup t × U) ℂ)
    (m : Matrix (F.Tup t) (F.Tup t × F.Tup t) ℂ) (hm : ∀ z x : F.Tup t, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (u : Matrix U T ℂ) (u' : Matrix U' T ℂ)
    (hu : Γ * u' = Matrix.of fun (p : U × F.Tup t) (x : T) => u p.1 x) :
    longPassIn (V := V) Γ Φ m * ((1 : Matrix (V × F.Tup t) (V × F.Tup t) ℂ) ⊗ₖ u') =
      ((1 : Matrix V V ℂ) ⊗ₖ (Φ * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ u))).submatrix
        (Equiv.prodAssoc V U (F.Tup t)) (Equiv.prodAssoc V (F.Tup t) T) := by
  ext ⟨⟨v, w⟩, r⟩ ⟨⟨x, r'⟩, x₀⟩
  have hu1 : ∀ u₁ r₁, ∑ u'', Γ (u₁, r₁) u'' * u' u'' x₀ = u u₁ x₀ := fun u₁ r₁ => by
    have e := congrFun (congrFun hu (u₁, r₁)) x₀
    simpa only [Matrix.mul_apply, Matrix.of_apply] using e
  have lhs : (longPassIn (V := V) Γ Φ m * ((1 : Matrix (V × F.Tup t) (V × F.Tup t) ℂ) ⊗ₖ u') :
      Matrix ((V × U) × F.Tup t) ((V × F.Tup t) × T) ℂ) ((v, w), r) ((x, r'), x₀) =
      (if v = x then 1 else 0) * ∑ u'', longPassFurther Γ Φ m (w, r) (r', u'') * u' u'' x₀ := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, longPassIn, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  rw [lhs]
  have inner : ∑ u'', longPassFurther Γ Φ m (w, r) (r', u'') * u' u'' x₀ = ∑ u₁, Φ (w, r) (r', u₁) * u u₁ x₀ := by
    simp only [longPassFurther, Matrix.of_apply]
    calc ∑ u'', (∑ u₁, ∑ r₁, ∑ b, Γ (u₁, r₁) u'' * Φ (w, b) (r', u₁) * m r (b, r₁)) * u' u'' x₀
        = ∑ u₁, ∑ b, Φ (w, b) (r', u₁) * (∑ r₁, m r (b, r₁) * ∑ u'', Γ (u₁, r₁) u'' * u' u'' x₀) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [sum4_longerFree]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u₁, Φ (w, r) (r', u₁) * u u₁ x₀ := by
          simp only [hu1, ← Finset.mul_sum, ← Finset.sum_mul, hm]
          simp
  rw [inner]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Source

section Phi

variable (F : CodeFamily Bool) {N Pn : ℕ} (s : Fin N → Bool) (t : Fin Pn → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **The unit of the lists passes the further lists by the exchange**: `Φ (r ⊗ 𝟙 ⊗ y) = (𝟙 ⊗ c_{ℛ,Y}(r ⊗ y))`. -/
theorem longPhi_mul_unitIns (Pc : F.Carrier Y) :
    longPhi F s t Pc * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ unitIns (F := F) s Y) =
      (unitIns (F := F) s Y ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage Pc t := by
  ext ⟨⟨g, y⟩, r⟩ ⟨ra, y₀⟩
  have e2 : ∀ (h : F.Tup t), F.framePassage Pc t (y, r) (h, y₀) = cableBlocks (fun i => Pc.pass (t i)) r h y y₀ :=
    fun _ => rfl
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, unitIns,
    Matrix.of_apply, longPhi_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [e2 ra, Finset.sum_comm]
  simp only [← Finset.sum_mul, long_sum_tailCross F s t g, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Phi

section Assoc

variable {Lx U Y R : Type} [Fintype Lx] [DecidableEq Lx] [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R]

theorem one_kron_mul_assoc_longerFree {Z : Type} (u : Matrix U Y ℂ) (Pm : Matrix (Y × R) (R × Y) ℂ)
    (g : Z → Lx × (R × Y)) :
    ((1 : Matrix Lx Lx ℂ) ⊗ₖ ((u ⊗ₖ (1 : Matrix R R ℂ)) * Pm)).submatrix (Equiv.prodAssoc Lx U R) g =
      (((1 : Matrix Lx Lx ℂ) ⊗ₖ u) ⊗ₖ (1 : Matrix R R ℂ)) *
        ((1 : Matrix Lx Lx ℂ) ⊗ₖ Pm).submatrix (Equiv.prodAssoc Lx Y R) g := by
  ext ⟨⟨x, w⟩, r⟩ z
  obtain ⟨x', ⟨r', y'⟩⟩ := g z
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Assoc

section Core

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Lx : Type} [Fintype Lx] [DecidableEq Lx] {Pn : ℕ} {t : Fin Pn → Bool}

include hM in
/-- **Through the free modules, a passage over `𝒪 ⊗ ℛ` beside the identity of `ℛ` is the passage over `𝒪` beside
`ℛ`, the further list carried past the string**: if `ℛ` has the copying product and acts from the left on `X̲ ⊗ ℛ`
through a unitary passage `τ`, and `longPassOut Γ τ m R' = (R ⊗ 1) longPassIn Γ Φ m`, then
`freeLA^* R' freeRA = (freeL^* R freeR ⊗ 1)(1 ⊗ c_{ℛ,T})`. -/
theorem longerPass_free_of_passage (Pc : F.Carrier Y)
    (hm : ∀ z x y : F.Tup t, F.frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0)
    {r' l' : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    (hr' : IsRightActionOf (CodeFamily.appendSort t bundleSort) r')
    (hl' : IsLeftActionOf (CodeFamily.appendSort t bundleSort) l')
    {r l : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} (hr : IsRightActionOf bundleSort r)
    (τ : Matrix (Lx × F.Tup t) (F.Tup t × Lx) ℂ) (hτ : τ * τᴴ = 1)
    (hlt : ∀ ρ, l' (tailVec F bundleSort t (Pi.single ρ 1)) = passLeftAct (F.frameMul t) τ (Pi.single ρ 1))
    (R' : Matrix ((F.Tup (CodeFamily.appendSort t bundleSort) × Y) × (Lx × F.Tup t))
      ((Lx × F.Tup t) × (F.Tup (CodeFamily.appendSort t bundleSort) × Y)) ℂ)
    (hR's : R'ᴴ * R' = balanceWith (CodeFamily.appendSort t bundleSort) r'
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort)))
    (hR't : R' * R'ᴴ = balanceWith (CodeFamily.appendSort t bundleSort)
      (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l')
    (R : Matrix ((F.Tup bundleSort × Y) × Lx) (Lx × (F.Tup bundleSort × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort))
    (hRt : R * Rᴴ = balanceWith bundleSort (adjRight F bundleSort Pc) l)
    (hpass : longPassOut (longOut F bundleSort t Pc) τ (F.frameMul t) * R' =
      (R ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (V := Lx) (longOut F bundleSort t Pc) (longPhi F bundleSort t Pc) (F.frameMul t)) :
    ((freeLA (CodeFamily.appendSort t bundleSort) Y Pc l')ᴴ * R' *
        freeRA (CodeFamily.appendSort t bundleSort) Y r').submatrix (Equiv.prodAssoc Y Lx (F.Tup t))
        (Equiv.prodAssoc Lx (F.Tup t) Y).symm =
      (((freeL Pc l)ᴴ * R * freeR Y r) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Lx Y (F.Tup t)) id := by
  have hΓu := longOut_unitary F bundleSort t Pc
  have hO := longOut_mul_unitIns F bundleSort t (Y := Y) Pc
  have hL := free_corner (CodeFamily.appendSort t bundleSort) Pc hr' R' hR's hR't
  have hB : (freeL Pc l)ᴴ * R * freeR Y r = (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix Lx Lx ℂ))ᴴ * R *
      ((1 : Matrix Lx Lx ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) := by
    rw [freeL_eq_freeLA hM, freeR_eq_freeRA hM]
    exact free_corner bundleSort Pc hr R hRs hRt
  have hAA : ∀ σ ρ, passLeftAct (F.frameMul t) τ (Pi.single σ 1) * passLeftAct (F.frameMul t) τ (Pi.single ρ 1) =
      if σ = ρ then passLeftAct (F.frameMul t) τ (Pi.single σ 1) else 0 := by
    intro σ ρ
    rw [← hlt σ, ← hlt ρ, ← hl'.mul, frameProd_tailVec, frameProd_single_of_copying t hm]
    by_cases h : σ = ρ
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [hl'.expand]
      simp [tailVec]
  have hAs := sum_passLeftAct_mul_adj (F.frameMul t) hm τ hτ
  have hAh : ∀ σ, (passLeftAct (F.frameMul t) τ (Pi.single σ 1))ᴴ = passLeftAct (F.frameMul t) τ (Pi.single σ 1) :=
    herm_of_orthogonal (fun ρ => passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) hAA hAs
  have hRR : R' * (R'ᴴ * R') = R' :=
    mul_gram_of_idem R' (by rw [hR's]; exact balanceWith_idem hr' isLeftActionOf_adjLeft)
  have hBh : (balanceWith (CodeFamily.appendSort t bundleSort) (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l')ᴴ =
      balanceWith (CodeFamily.appendSort t bundleSort) (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l' := by
    rw [← hR't, conjTranspose_mul, conjTranspose_conjTranspose]
  have hby : balanceWith (CodeFamily.appendSort t bundleSort) (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l' *
      (R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y)) =
      R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) := by
    rw [← hR't, show R' * R'ᴴ * (R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
      unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y)) = R' * (R'ᴴ * R') *
      ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) by
        simp only [Matrix.mul_assoc], hRR]
  generalize hyv : R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
    unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) = yv at hby
  have hy : ∀ ρ, ((1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y)
        (F.Tup (CodeFamily.appendSort t bundleSort) × Y) ℂ) ⊗ₖ passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) * yv =
      (((furtherSlice (longOut F bundleSort t Pc) ρ)ᴴ * furtherSlice (longOut F bundleSort t Pc) ρ) ⊗ₖ
        (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) * yv := by
    intro ρ
    have hadj := adjRight_tailVec_eq_slice F bundleSort t Pc ρ (listRight_single_of_copying t hm ρ)
    have hbal := balanceWith_balance (isRightActionOf_adjRight (sort := CodeFamily.appendSort t bundleSort) Pc) hl'
      (tailVec F bundleSort t (Pi.single ρ 1))
    rw [hlt ρ, hadj] at hbal
    have hbal' := congrArg conjTranspose hbal
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh, hAh,
      conjTranspose_conjTranspose] at hbal'
    rw [← hby, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbal']
  have hcrux := longPassOut_unit_of_balanced (longOut F bundleSort t Pc) hΓu.1 hΓu.2 τ
    (F.frameMul t) (unitIns (F := F) bundleSort Y) (unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) hO _ hy
  rw [← hyv, ← Matrix.mul_assoc (longPassOut _ _ _) R', hpass, Matrix.mul_assoc (R ⊗ₖ _),
    longPassIn_one_unitIns t _ _ _ (F.frame_mul_unit t) _ _ hO, longPhi_mul_unitIns,
    one_kron_mul_assoc_longerFree] at hcrux
  rw [hL, hB, Matrix.mul_assoc _ R']
  have hsub : ∀ {A B C : Type} [Fintype B] (Am : Matrix A B ℂ) (Bm : Matrix B C ℂ) {C' : Type} (f : C' → C),
      (Am * Bm).submatrix id f = Am * Bm.submatrix id f := fun _ _ _ _ => rfl

  rw [show ((unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y ⊗ₖ
      (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ))ᴴ * (R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
      unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y))).submatrix (Equiv.prodAssoc Y Lx (F.Tup t))
      (Equiv.prodAssoc Lx (F.Tup t) Y).symm = (((unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y ⊗ₖ
      (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ))ᴴ * (R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
      unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y))).submatrix (Equiv.prodAssoc Y Lx (F.Tup t)) id).submatrix
      id (Equiv.prodAssoc Lx (F.Tup t) Y).symm from rfl, ← hcrux, hsub, hsub, hsub, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rfl

end Core

end SymPlGH.Paper.Section15Steps
