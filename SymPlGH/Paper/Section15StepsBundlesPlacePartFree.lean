module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartLift
public import SymPlGH.Paper.Section15StepsBundlesLongerFree
public import SymPlGH.Paper.Section15StepsListTrace
public import SymPlGH.Paper.Section15StepsListStar

/-!
# Section 15.11, Lemma 15.56 (c) on the free modules for any further list

For the lift `X^♮'` of an object over `𝒪 ⊗ ℛ`, `ℛ` a list algebra of further numbers on any kinds `t` (its product
need not be that of functions), read on the free modules `X^♮' ⊗_{𝒪⊗ℛ} ((𝒪 ⊗ ℛ) ⊗ T) = (X̲ ⊗ ℛ) ⊗ T` and
`((𝒪 ⊗ ℛ) ⊗ T) ⊗_{𝒪⊗ℛ} X^♮' = T ⊗ (X̲ ⊗ ℛ)`, the passage through a string `T` of legs is the passage `R̲_{X,T}` of the
bundle beside `ℛ`, the further list first carried past `T` (proof of Lemmas 15.57 and 15.59):

  `freeLA^* R_{X^♮',T} freeRA = (R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})`.

* `sum_slice_gram`: the rows of `Γ` at the further lists, summed against the right multiplications, are the rows;
* `longPassOut_unit_of_balanced_sum`: the target comparison reads the unit, from the summed identity;
* `tailAct_isLeftActionOf`, `tailAct_mul_tau`: `ℛ` acts on `X̲ ⊗ ℛ` by `τ (L_η ⊗ 1) τ^*`;
* `longerPass_free_gen`: the statement for any passage over `𝒪 ⊗ ℛ` beside the identity of `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Slices

variable {U U' V R T Z : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V]
  [DecidableEq V] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]

/-- **The rows of `Γ` at the further lists, summed against the right multiplications, are the rows**: for a
coisometry `Γ` and a product with `∑_ρ m(ρ; b, ρ) = 1`, `∑_ρ Γ_ρ Γ^* (1 ⊗ R_ρ) Γ = ∑_ρ Γ_ρ`. -/
theorem sum_slice_gram (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (m : Matrix R (R × R) ℂ)
    (hdiag : ∀ b, ∑ ρ, m ρ (b, ρ) = 1) :
    ∑ ρ, furtherSlice Γ ρ * Γᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulM m (Pi.single ρ 1)) * Γ =
      ∑ ρ, furtherSlice Γ ρ := by
  have hsel : ∀ ρ, furtherSlice Γ ρ * Γᴴ = Matrix.of fun (u : U) (p : U × R) => if p = (u, ρ) then (1 : ℂ) else 0 := by
    intro ρ
    ext u p
    have e := congrFun (congrFun hΓ (u, ρ)) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
    simp only [Matrix.mul_apply, furtherSlice, Matrix.of_apply, Matrix.conjTranspose_apply, e, eq_comm]
  simp only [hsel]
  ext u u'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, furtherSlice, rightMulM, Prod.mk.injEq, ite_and, Pi.single_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, hdiag b, one_mul]

/-- **On the products balanced in the further lists, the target comparison reads the unit**, from the summed
identity: if `(1 ⊗ l(e_ρ)) y = (Γ^* (1 ⊗ R_ρ) Γ ⊗ 1) y` for every further list `ρ`, then
`((u ⊗ 1) ⊗ 1)^* longPassOut Γ τ m y = (u' ⊗ 1)^* y`, where `Γ u' = u ⊗ 𝟙`. -/
theorem longPassOut_unit_of_balanced_sum (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (hΓ' : Γᴴ * Γ = 1)
    (τ : Matrix (V × R) (R × V) ℂ) (m : Matrix R (R × R) ℂ) (hdiag : ∀ b, ∑ ρ, m ρ (b, ρ) = 1)
    (u : Matrix U T ℂ) (u' : Matrix U' T ℂ)
    (hu : Γ * u' = Matrix.of fun (p : U × R) (x : T) => u p.1 x) (y : Matrix (U' × (V × R)) Z ℂ)
    (hy : ∀ ρ, ((1 : Matrix U' U' ℂ) ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      ((Γᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulM m (Pi.single ρ 1)) * Γ) ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) * y) :
    ((u ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (longPassOut Γ τ m * y) =
      ((u' ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ))ᴴ * y).submatrix (Equiv.prodAssoc T V R) id := by
  have hu' : u'ᴴ = ∑ ρ, uᴴ * furtherSlice Γ ρ := by
    rw [sum_adj_mul_furtherSlice, ← hu, conjTranspose_mul, Matrix.mul_assoc, hΓ', Matrix.mul_one]
  have hslice : ∀ ρ, (furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      ((furtherSlice Γ ρ * Γᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulM m (Pi.single ρ 1)) * Γ) ⊗ₖ
        (1 : Matrix (V × R) (V × R) ℂ)) * y := by
    intro ρ
    rw [show furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1) =
        (furtherSlice Γ ρ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) *
          ((1 : Matrix U' U' ℂ) ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], Matrix.mul_assoc, hy, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hS : (∑ ρ, furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      ((∑ ρ, furtherSlice Γ ρ) ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) * y := by
    rw [Matrix.sum_mul, ← sum_slice_gram Γ hΓ m hdiag, ← sum_kron_const, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => hslice ρ
  rw [longPassOut_eq_slices, ← Matrix.submatrix_id_id y, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.submatrix_id_id, hS, conj_kron_assoc_unit, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_sum, ← hu', conjTranspose_kronecker, conjTranspose_one]

end Slices

section Tail

variable {F : CodeFamily Bool} {N Pn : ℕ} (s : Fin N → Bool) (t : Fin Pn → Bool) {W : Type} [Fintype W]
  [DecidableEq W]

/-- **The further numbers act through the elements constant on `𝒩`.** -/
theorem tailAct_isLeftActionOf {l' : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix W W ℂ}
    (hl' : IsLeftActionOf (F := F) (CodeFamily.appendSort t s) l') :
    IsLeftActionOf (F := F) t (fun η => l' (tailVec F s t η)) where
  expand η := by
    rw [hl'.expand (tailVec F s t η)]
    simp only [hl'.expand (tailVec F s t (Pi.single _ 1)), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [tailVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_ite_eq]
    simp
  mul η η' := by rw [← frameProd_tailVec, hl'.mul]
  unit := by
    have : tailVec F s t (F.frameUnit t) = F.frameUnit (CodeFamily.appendSort t s) := rfl
    rw [this, hl'.unit]

/-- **The further numbers act on `W ⊗ ℛ` by `τ (L_η ⊗ 1) τ^*`**: a left action of `ℛ` on `W ⊗ ℛ` whose points act
through the passage `τ`, `l(δ_a) = passLeftAct τ δ_a`, satisfies `l(η) τ = τ (L_η ⊗ 1)`. -/
theorem tailAct_mul_tau {A : (F.Tup t → ℂ) → Matrix (W × F.Tup t) (W × F.Tup t) ℂ}
    (hA : IsLeftActionOf (F := F) t A) (τ : Matrix (W × F.Tup t) (F.Tup t × W) ℂ)
    (hA1 : ∀ a, A (Pi.single a 1) = passLeftAct (F.frameMul t) τ (Pi.single a 1)) (η : F.Tup t → ℂ) :
    A η * τ = τ * (listLeft F t η ⊗ₖ (1 : Matrix W W ℂ)) := by
  have col : ∀ (c : F.Tup t) (p : W × F.Tup t) (x : W),
      τ p (c, x) = ∑ r'', A (Pi.single c 1) p (x, r'') := by
    intro c p x
    rw [hA1]
    exact (passLeftAct_unit (F.frameMul t) (F.frame_mul_unit t) τ c p.1 x p.2).symm
  ext ⟨w, b⟩ ⟨a, x⟩
  have e1 : (A η * τ) (w, b) (a, x) = ∑ r'', (A η * A (Pi.single a 1)) (w, b) (x, r'') := by
    simp only [Matrix.mul_apply, col a, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e1, ← hA.mul, hA.expand (F.frameProd t η (Pi.single a 1))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← col]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  congr 1
  simp only [CodeFamily.frameProd, listLeft, leftMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Tail

section Star

variable {F : CodeFamily Bool}

/-- **Every left multiplication of a list algebra with at least one number has an adjoint left multiplication.** -/
theorem listLeft_star_pos {Pt : ℕ} (t : Fin (Pt + 1) → Bool) (η : F.Tup t → ℂ) :
    ∃ η', (listLeft F t η)ᴴ = listLeft F t η' := by
  rcases Pt with _ | n
  · refine ⟨star η, ?_⟩
    have hm := frameMul_one_number F (t : Fin 1 → Bool)
    ext z x
    simp only [Matrix.conjTranspose_apply, listLeft, leftMulM, Matrix.of_apply, hm, star_sum,
      star_mul', apply_ite star, star_one, star_zero, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a = x <;> by_cases h2 : x = z <;> by_cases h3 : a = z <;> simp_all
  · exact listLeft_star_two F t η

end Star

section Core

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Lx : Type} [Fintype Lx] [DecidableEq Lx] {Pn : ℕ} {t : Fin Pn → Bool}

include hM in
/-- **Through the free modules, a passage over `𝒪 ⊗ ℛ` beside the identity of `ℛ` is the passage over `𝒪` beside
`ℛ`, the further list carried past the string**, for any further list: if `ℛ` acts from the left on `X̲ ⊗ ℛ`
through a unitary passage `τ`, and `longPassOut Γ τ m R' = (R ⊗ 1) longPassIn Γ Φ m`, then
`freeLA^* R' freeRA = (freeL^* R freeR ⊗ 1)(1 ⊗ c_{ℛ,T})`. -/
theorem longerPass_free_gen (Pc : F.Carrier Y)
    (hstar : ∀ a : F.Tup t, ∃ η', (listLeft F t (Pi.single a 1))ᴴ = listLeft F t η')
    {r' l' : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    (hr' : IsRightActionOf (CodeFamily.appendSort t bundleSort) r')
    (hl' : IsLeftActionOf (CodeFamily.appendSort t bundleSort) l')
    {r l : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} (hr : IsRightActionOf bundleSort r)
    (τ : Matrix (Lx × F.Tup t) (F.Tup t × Lx) ℂ) (hτ : τ * τᴴ = 1) (hτ' : τᴴ * τ = 1)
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
  have hA := tailAct_isLeftActionOf bundleSort t hl'
  have hAc : ∀ η, l' (tailVec F bundleSort t η) = τ * (listLeft F t η ⊗ₖ (1 : Matrix Lx Lx ℂ)) * τᴴ := by
    intro η
    rw [← tailAct_mul_tau t hA τ hlt η, Matrix.mul_assoc, hτ, Matrix.mul_one]
  have hGr : ∀ η, adjRight F (CodeFamily.appendSort t bundleSort) Pc (tailVec F bundleSort t η) =
      (longOut F bundleSort t Pc)ᴴ * ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ listRight F t η) *
        longOut F bundleSort t Pc := by
    intro η
    rw [Matrix.mul_assoc, ← longOut_adjRight_tail F bundleSort t Pc η, ← Matrix.mul_assoc, hΓu.2, Matrix.one_mul]
  have hy : ∀ ρ, ((1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y)
        (F.Tup (CodeFamily.appendSort t bundleSort) × Y) ℂ) ⊗ₖ passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) * yv =
      (((longOut F bundleSort t Pc)ᴴ * ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ
          rightMulM (F.frameMul t) (Pi.single ρ 1)) * longOut F bundleSort t Pc) ⊗ₖ
        (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) * yv := by
    intro ρ
    obtain ⟨η', hη'⟩ := hstar ρ
    have hη'' : (listLeft F t η')ᴴ = listLeft F t (Pi.single ρ 1) := by
      rw [← hη', conjTranspose_conjTranspose]
    have hR'' := listRight_adj_of_listLeft_adj F t η' (Pi.single ρ 1) hη''
    have hbal := balanceWith_balance (isRightActionOf_adjRight (sort := CodeFamily.appendSort t bundleSort) Pc) hl'
      (tailVec F bundleSort t η')
    have hbal' := congrArg conjTranspose hbal
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh] at hbal'
    have e1 : (l' (tailVec F bundleSort t η'))ᴴ = passLeftAct (F.frameMul t) τ (Pi.single ρ 1) := by
      rw [hAc, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
        conjTranspose_one, hη'', ← Matrix.mul_assoc, ← hAc, hlt]
    have e2 : (adjRight F (CodeFamily.appendSort t bundleSort) Pc (tailVec F bundleSort t η'))ᴴ =
        (longOut F bundleSort t Pc)ᴴ * ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ
          rightMulM (F.frameMul t) (Pi.single ρ 1)) * longOut F bundleSort t Pc := by
      rw [hGr, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
        conjTranspose_one, hR'', Matrix.mul_assoc]
    rw [e1, e2] at hbal'
    rw [← hby, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbal']
  have hcrux := longPassOut_unit_of_balanced_sum (longOut F bundleSort t Pc) hΓu.1 hΓu.2 τ
    (F.frameMul t) (frameMul_diag_sum F t) (unitIns (F := F) bundleSort Y) (unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) hO _ hy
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

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

/-- **The passage of the lift over `𝒪 ⊗ ℛ` through a string**, on `X̲ ⊗ ℛ`. -/
abbrev frontPass (T : List Bool) :
    Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort) × strType q T) × (B.L × (shoreFamily M).Tup t))
      ((B.L × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort) × strType q T)) ℂ :=
  (frontLift M xfer roots conj keep positive d B t).R T

/-- **Lemma 15.56 on the free modules, for the bundle and any further list**: the passage of the lift over
`𝒪 ⊗ ℛ` through a string `T`, read on the free modules, is `(R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})`. -/
theorem frontLift_pass_free (T : List Bool) :
    ((freeLA (CodeFamily.appendSort t bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
        (frontBim M xfer roots conj keep positive d B t).l)ᴴ * frontPass M xfer roots conj keep positive d B t T *
        freeRA (CodeFamily.appendSort t bundleSort) (strType q T) (frontBim M xfer roots conj keep positive d B t).r).submatrix
        (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup t)) (Equiv.prodAssoc B.L ((shoreFamily M).Tup t) (strType q T)).symm =
      ((show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t).submatrix
          (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup t)) id := by
  have hLL := longer_lists M xfer roots conj keep positive d bundleSort t hpc B.X B.i B.hi B.hii
  exact longerPass_free_gen (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T)
    (fun a => listLeft_star_pos t _)
    (frontBim M xfer roots conj keep positive d B t).isRightActionOf
    (frontBim M xfer roots conj keep positive d B t).isLeftActionOf
    B.base.Λ.bim.isRightActionOf _ hLL.2.1.1.1 hLL.2.1.1.2 (fun ρ => hLL.1.2.1 (Pi.single ρ 1))
    _ ((frontLift M xfer roots conj keep positive d B t).isPass T).1
    ((frontLift M xfer roots conj keep positive d B t).isPass T).2.1
    _ (B.base.isPass T).1 (B.base.isPass T).2.1 (hLL.2.2.1 T)

end Bundle

end SymPlGH.Paper.Section15Steps
