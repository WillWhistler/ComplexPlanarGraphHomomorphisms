module

public import SymPlGH.Paper.Section15StepsBundlesLongerFree
public import SymPlGH.Paper.Section15StepsBundlesPairTriple
public import SymPlGH.Paper.Section15StepsBundlesWireLemma

/-!
# Section 15.11, Lemma 15.57: a coarse label wire, a bundle and a string of legs satisfy the Yang–Baxter relation

For a further list algebra `ℛ` with the copying product, the lift `X^♮'` of an object over `𝒪 ⊗ ℛ` is `X̲ ⊗ ℛ`, on which
`ℛ` acts from the left through the passage `τ : ℛ ⊗ X̲ → X̲ ⊗ ℛ` (Lemma 15.56). The passage of the lift through a string
`T` commutes with this left action; read on the free modules, with the passage beside `ℛ` (`longerPass_free_of_passage`),
this is the Yang–Baxter relation of `ℛ`, the bundle and the string:

  `(R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})(τ ⊗ 1) = (1 ⊗ τ)(c_{ℛ,T} ⊗ 1)(1 ⊗ R̲_{X,T})`

(Lemma 15.57; the coarse label wires pass the bundle by `τ`).

* `sum_tailCross_first`: the unit of the lists passes the further lists, summed on the incoming side;
* `unitIns_adj_adjLeft_tailVec`: the unit row of the left action of a point of `ℛ`, through `Γ`;
* `furtherSlice_mul_adj_ne`, `unitIns_slice_balanced`, `unitIns_adjLeft_balanced`: on products balanced in the further
  lists, the rows of `Γ` at `ρ` read the action of `ρ`;
* `longerPass_left_free_of_passage`: the left action of `ℛ` through the free modules;
* `codeYB_of_passage`, `bundleCode_yb`: the Yang–Baxter relation.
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

section Tail

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The crossing of the further lists, summed over the incoming lists**, is the identity of the further lists. -/
theorem sum_tailCross_first (y : F.Tup s) (A C : F.Tup t) :
    ∑ w, F.tailCross t s w y A C = if A = C then 1 else 0 := by
  have h := sum_tailCross_in F s t C A y
  have e : ∑ w, F.tailCross t s w y A C = star (∑ w, F.tailCross s t C A y w) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← tailCross_star F s t w y A C, star_star]
  rw [e, h]
  by_cases hAC : A = C
  · subst hAC; simp
  · simp [hAC, Ne.symm hAC]

end Tail

section UnitRow

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

theorem furtherSlice_eq_one_mul {U U' R : Type} [Fintype U] [DecidableEq U] [Fintype U'] [Fintype R]
    [DecidableEq R] (Γ : Matrix (U × R) U' ℂ) (ρ : R) :
    furtherSlice Γ ρ = furtherSlice (1 : Matrix (U × R) (U × R) ℂ) ρ * Γ := by
  ext u u'
  simp [furtherSlice, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The unit row of the left action of a point of `ℛ`, through `Γ`**: `𝟙^* l(1 ⊗ e_c)` over `𝒩'` is
`∑_ρ c_{ℛ,Y}(· ⊗ ρ → e_c ⊗ ·) 𝟙^* Γ_ρ`, the point carried past `Y` (the lists `𝒩` are passed by the exchange). -/
theorem unitIns_adj_adjLeft_tailVec (Pc : F.Carrier Y)
    (hm : ∀ z x y : F.Tup t, F.frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0) (c : F.Tup t) :
    (unitIns (F := F) (CodeFamily.appendSort t s) Y)ᴴ *
        adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t (Pi.single c 1)) =
      ∑ ρ, (Matrix.of fun (y y' : Y) => F.framePassage Pc t (y, ρ) (c, y')) *
        ((unitIns (F := F) s Y)ᴴ * furtherSlice (longOut F s t Pc) ρ) := by
  have hu := longOut_unitary F s t Pc
  have hO := longOut_mul_unitIns F s t (Y := Y) Pc
  have hu' : unitIns (F := F) (CodeFamily.appendSort t s) Y = (longOut F s t Pc)ᴴ *
      Matrix.of fun (p : (F.Tup s × Y) × F.Tup t) (x : Y) => unitIns (F := F) s Y p.1 x := by
    rw [← hO, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]
  have key : (Matrix.of fun (p : (F.Tup s × Y) × F.Tup t) (x : Y) => unitIns (F := F) s Y p.1 x)ᴴ *
      passLeftAct (F.frameMul t) (longPhi F s t Pc) (Pi.single c 1) =
      ∑ ρ, (Matrix.of fun (y y' : Y) => F.framePassage Pc t (y, ρ) (c, y')) *
        ((unitIns (F := F) s Y)ᴴ * furtherSlice (1 : Matrix ((F.Tup s × Y) × F.Tup t) _ ℂ) ρ) := by
    ext y ⟨⟨g', y'⟩, r'⟩
    have e2 : ∀ (h : F.Tup t), F.framePassage Pc t (y, r') (h, y') =
        cableBlocks (fun i => Pc.pass (t i)) r' h y y' := fun _ => rfl
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.of_apply, unitIns, passLeftAct_single_apply, hm, furtherSlice, Matrix.one_apply, Prod.mk.injEq,
      longPhi_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [e2 c]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_tailCross_first F s t, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hu', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, longOut_adjLeft_tailVec,
    ← Matrix.mul_assoc, key, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [furtherSlice_eq_one_mul (longOut F s t Pc) ρ]
  simp only [Matrix.mul_assoc]

end UnitRow

section Balanced

variable {U U' W T Z R : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype W]
  [DecidableEq W] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]

/-- **The rows of a unitary at two further lists are orthogonal.** -/
theorem furtherSlice_mul_adj_ne (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (σ ρ : R) :
    furtherSlice Γ σ * (furtherSlice Γ ρ)ᴴ = if σ = ρ then 1 else 0 := by
  ext u u₂
  have e := congrFun (congrFun hΓ (u, σ)) (u₂, ρ)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, furtherSlice, Matrix.of_apply]
  rw [e]
  by_cases h : σ = ρ
  · subst h; simp [Matrix.one_apply]
  · simp [h]

/-- **On products balanced in the further lists, the rows of `Γ` at `ρ` read the action of `ρ`**:
`(𝟙^* Γ_ρ ⊗ 1) y = (1 ⊗ A_ρ)(𝟙'^* ⊗ 1) y`, `Γ 𝟙' = 𝟙 ⊗ 𝟙`. -/
theorem unitIns_slice_balanced (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (hΓ' : Γᴴ * Γ = 1)
    (u : Matrix U T ℂ) (u' : Matrix U' T ℂ) (hu : Γ * u' = Matrix.of fun (p : U × R) (x : T) => u p.1 x)
    (A : R → Matrix W W ℂ) (y : Matrix (U' × W) Z ℂ)
    (hy : ∀ ρ, ((1 : Matrix U' U' ℂ) ⊗ₖ A ρ) * y = (((furtherSlice Γ ρ)ᴴ * furtherSlice Γ ρ) ⊗ₖ
      (1 : Matrix W W ℂ)) * y) (ρ : R) :
    ((uᴴ * furtherSlice Γ ρ) ⊗ₖ (1 : Matrix W W ℂ)) * y =
      ((1 : Matrix T T ℂ) ⊗ₖ A ρ) * ((u' ⊗ₖ (1 : Matrix W W ℂ))ᴴ * y) := by
  have hu' : u'ᴴ = ∑ σ, uᴴ * furtherSlice Γ σ := by
    rw [sum_adj_mul_furtherSlice, ← hu, conjTranspose_mul, Matrix.mul_assoc, hΓ', Matrix.mul_one]
  have e1 : u'ᴴ * (furtherSlice Γ ρ)ᴴ = uᴴ := by
    rw [hu', Matrix.sum_mul]
    simp only [Matrix.mul_assoc, furtherSlice_mul_adj_ne Γ hΓ]
    rw [Finset.sum_eq_single ρ (fun σ _ hσ => by rw [if_neg hσ, Matrix.mul_zero]) (by simp), if_pos rfl,
      Matrix.mul_one]
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, show u'ᴴ ⊗ₖ A ρ = (u'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * ((1 : Matrix U' U' ℂ) ⊗ₖ A ρ) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], Matrix.mul_assoc, hy ρ, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, e1]

end Balanced

section Core

variable {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y]
  {Lx : Type} [Fintype Lx] [DecidableEq Lx] {Pn : ℕ} {t : Fin Pn → Bool}

/-- The passage of the further lists through `Y` at `ρ → c`: `y ↦ c_{ℛ,Y}(·, ρ → c, ·)`. -/
def passSlice (Pc : F.Carrier Y) (ρ c : F.Tup t) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => F.framePassage Pc t (y, ρ) (c, y')

/-- **The left action of `ℛ` through the free modules**: if the passage `R'` over `𝒪 ⊗ ℛ` commutes with the left
actions, then read on the free modules `R̲' (A_c ⊗ 1) = (∑_ρ c_{ℛ,T}(ρ → c) ⊗ A_ρ) R̲'`, `A_c = passLeftAct τ e_c`. -/
theorem longerPass_left_free_of_passage (Pc : F.Carrier Y)
    (hm : ∀ z x y : F.Tup t, F.frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0)
    {r' l' : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    (hr' : IsRightActionOf (CodeFamily.appendSort t bundleSort) r')
    (hl' : IsLeftActionOf (CodeFamily.appendSort t bundleSort) l')
    (hc : ∀ η η', r' η * l' η' = l' η' * r' η)
    (τ : Matrix (Lx × F.Tup t) (F.Tup t × Lx) ℂ) (hτ : τ * τᴴ = 1)
    (hlt : ∀ ρ, l' (tailVec F bundleSort t (Pi.single ρ 1)) = passLeftAct (F.frameMul t) τ (Pi.single ρ 1))
    (R' : Matrix ((F.Tup (CodeFamily.appendSort t bundleSort) × Y) × (Lx × F.Tup t))
      ((Lx × F.Tup t) × (F.Tup (CodeFamily.appendSort t bundleSort) × Y)) ℂ)
    (hR's : R'ᴴ * R' = balanceWith (CodeFamily.appendSort t bundleSort) r'
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort)))
    (hR't : R' * R'ᴴ = balanceWith (CodeFamily.appendSort t bundleSort)
      (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l')
    (hRl : ∀ η, R' * (l' η ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y) _ ℂ)) =
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort) η ⊗ₖ (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) * R')
    (c : F.Tup t) :
    (freeLA (CodeFamily.appendSort t bundleSort) Y Pc l')ᴴ * R' * freeRA (CodeFamily.appendSort t bundleSort) Y r' *
        (passLeftAct (F.frameMul t) τ (Pi.single c 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ ρ, passSlice Pc ρ c ⊗ₖ passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) *
        ((freeLA (CodeFamily.appendSort t bundleSort) Y Pc l')ᴴ * R' *
          freeRA (CodeFamily.appendSort t bundleSort) Y r') := by
  have hΓu := longOut_unitary F bundleSort t Pc
  have hO := longOut_mul_unitIns F bundleSort t (Y := Y) Pc
  have hL := free_corner (CodeFamily.appendSort t bundleSort) Pc hr' R' hR's hR't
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
  -- every product balanced in the further lists
  have hyb : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (y : Matrix ((F.Tup (CodeFamily.appendSort t bundleSort) × Y) ×
      (Lx × F.Tup t)) Z ℂ), balanceWith (CodeFamily.appendSort t bundleSort)
        (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l' * y = y →
      ∀ ρ, ((1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y)
        (F.Tup (CodeFamily.appendSort t bundleSort) × Y) ℂ) ⊗ₖ passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) * y =
      (((furtherSlice (longOut F bundleSort t Pc) ρ)ᴴ * furtherSlice (longOut F bundleSort t Pc) ρ) ⊗ₖ
        (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) * y := by
    intro Z _ _ y hby ρ
    have hadj := adjRight_tailVec_eq_slice F bundleSort t Pc ρ (listRight_single_of_copying t hm ρ)
    have hbal := balanceWith_balance (isRightActionOf_adjRight (sort := CodeFamily.appendSort t bundleSort) Pc) hl'
      (tailVec F bundleSort t (Pi.single ρ 1))
    rw [hlt ρ, hadj] at hbal
    have hbal' := congrArg conjTranspose hbal
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh, hAh,
      conjTranspose_conjTranspose] at hbal'
    rw [← hby, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbal']
  set y0 := R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
    unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) with hy0
  have hby0 : balanceWith (CodeFamily.appendSort t bundleSort) (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l' *
      y0 = y0 := by
    rw [hy0, ← hR't, show R' * R'ᴴ * (R' * ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
      unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y)) = R' * (R'ᴴ * R') *
      ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) by
        simp only [Matrix.mul_assoc], hRR]
  have hrow := unitIns_adj_adjLeft_tailVec F bundleSort t Pc hm c
  have hsl := unitIns_slice_balanced (longOut F bundleSort t Pc) hΓu.1 hΓu.2 (unitIns (F := F) bundleSort Y)
    (unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) hO
    (fun ρ => passLeftAct (F.frameMul t) τ (Pi.single ρ 1)) y0 (hyb y0 hby0)
  have hcomm : ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ
      unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) *
      (passLeftAct (F.frameMul t) τ (Pi.single c 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (passLeftAct (F.frameMul t) τ (Pi.single c 1) ⊗ₖ
        (1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y) _ ℂ)) *
      ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hL, Matrix.mul_assoc _ ((1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) ⊗ₖ _), hcomm,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ R', ← hlt c, hRl]
  have e1 : (unitIns (F := F) (CodeFamily.appendSort t bundleSort) Y ⊗ₖ (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ))ᴴ *
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort) (tailVec F bundleSort t (Pi.single c 1)) ⊗ₖ
        (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) =
      ∑ ρ, (passSlice Pc ρ c ⊗ₖ (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) *
        (((unitIns (F := F) bundleSort Y)ᴴ * furtherSlice (longOut F bundleSort t Pc) ρ) ⊗ₖ
          (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hrow, ← sum_kron_const]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_kronecker_mul, Matrix.one_mul]
    rfl
  rw [← Matrix.mul_assoc _ (_ ⊗ₖ _) R', Matrix.mul_assoc _ R', ← hy0, e1, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Matrix.mul_assoc, hsl ρ, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hy0]
  simp only [Matrix.mul_assoc]

end Core

section YB

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Lx : Type} [Fintype Lx] [DecidableEq Lx] {Pn : ℕ} {t : Fin Pn → Bool}

/-- **The free reading of a passage beside `ℛ`, on `x ⊗ 𝟙`**: `R̲' (ι ⊗ 1) = (1 ⊗ ι) R̲`. -/
theorem longerFree_pairOnesIns (Pc : F.Carrier Y)
    (Rf : Matrix (Y × (Lx × F.Tup t)) ((Lx × F.Tup t) × Y) ℂ) (Rb : Matrix (Y × Lx) (Lx × Y) ℂ)
    (h : Rf.submatrix (Equiv.prodAssoc Y Lx (F.Tup t)) (Equiv.prodAssoc Lx (F.Tup t) Y).symm =
      (Rb ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Lx Y (F.Tup t)) id) :
    Rf * (pairOnesIns t Lx ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ pairOnesIns t Lx) * Rb := by
  have hU : ∀ w r w', ∑ a, F.framePassage Pc t (w, r) (a, w') = if w = w' then 1 else 0 :=
    framePassage_unitAcross F t Pc
  ext ⟨y, ⟨x, r⟩⟩ ⟨x₀, y₀⟩
  have e : ∀ r', Rf (y, (x, r)) ((x₀, r'), y₀) =
      ∑ y₁, Rb (y, x) (x₀, y₁) * F.framePassage Pc t (y₁, r) (r', y₀) := by
    intro r'
    have := congrFun (congrFun h ((y, x), r)) (x₀, (r', y₀))
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id] at this
    rw [this]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, pairOnesIns,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single x₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  rw [Finset.sum_congr rfl fun r' _ => e r', Finset.sum_comm]
  simp only [← Finset.mul_sum, hU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hM in
/-- **A further list, a bundle and a string satisfy the Yang–Baxter relation**: for a passage `R'` over `𝒪 ⊗ ℛ`
beside the identity of `ℛ` that commutes with the left actions, `ℛ` with the copying product acting on `X̲ ⊗ ℛ`
through the unitary passage `τ`,
`(R̲ ⊗ 1)(1 ⊗ c_{ℛ,T})(τ ⊗ 1) = (1 ⊗ τ)(c_{ℛ,T} ⊗ 1)(1 ⊗ R̲)`, `R̲ = freeL^* R freeR`. -/
theorem codeYB_of_passage (Pc : F.Carrier Y)
    (hm : ∀ z x y : F.Tup t, F.frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0)
    {r' l' : (F.Tup (CodeFamily.appendSort t bundleSort) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    (hr' : IsRightActionOf (CodeFamily.appendSort t bundleSort) r')
    (hl' : IsLeftActionOf (CodeFamily.appendSort t bundleSort) l')
    (hc : ∀ η η', r' η * l' η' = l' η' * r' η)
    {r l : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} (hr : IsRightActionOf bundleSort r)
    (τ : Matrix (Lx × F.Tup t) (F.Tup t × Lx) ℂ) (hτ : τ * τᴴ = 1)
    (hlt : ∀ ρ, l' (tailVec F bundleSort t (Pi.single ρ 1)) = passLeftAct (F.frameMul t) τ (Pi.single ρ 1))
    (R' : Matrix ((F.Tup (CodeFamily.appendSort t bundleSort) × Y) × (Lx × F.Tup t))
      ((Lx × F.Tup t) × (F.Tup (CodeFamily.appendSort t bundleSort) × Y)) ℂ)
    (hR's : R'ᴴ * R' = balanceWith (CodeFamily.appendSort t bundleSort) r'
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort)))
    (hR't : R' * R'ᴴ = balanceWith (CodeFamily.appendSort t bundleSort)
      (adjRight F (CodeFamily.appendSort t bundleSort) Pc) l')
    (hRl : ∀ η, R' * (l' η ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort) × Y) _ ℂ)) =
      (adjLeft (Y := Y) F (CodeFamily.appendSort t bundleSort) η ⊗ₖ (1 : Matrix (Lx × F.Tup t) _ ℂ)) * R')
    (R : Matrix ((F.Tup bundleSort × Y) × Lx) (Lx × (F.Tup bundleSort × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort))
    (hRt : R * Rᴴ = balanceWith bundleSort (adjRight F bundleSort Pc) l)
    (hpass : longPassOut (longOut F bundleSort t Pc) τ (F.frameMul t) * R' =
      (R ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (V := Lx) (longOut F bundleSort t Pc) (longPhi F bundleSort t Pc) (F.frameMul t)) :
    ((((freeL Pc l)ᴴ * R * freeR Y r) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Lx Y (F.Tup t))
          (Equiv.prodAssoc Lx (F.Tup t) Y) * (τ ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
        (Equiv.prodAssoc Y Lx (F.Tup t)).symm (Equiv.prodAssoc (F.Tup t) Lx Y).symm =
      ((1 : Matrix Y Y ℂ) ⊗ₖ τ) * (F.framePassage Pc t ⊗ₖ (1 : Matrix Lx Lx ℂ)).submatrix
          (Equiv.prodAssoc Y (F.Tup t) Lx).symm (Equiv.prodAssoc (F.Tup t) Y Lx).symm *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ((freeL Pc l)ᴴ * R * freeR Y r)) := by
  have hi := longerPass_free_of_passage hM Pc hm hr' hl' hr τ hτ hlt R' hR's hR't R hRs hRt hpass
  have hlf := longerPass_left_free_of_passage Pc hm hr' hl' hc τ hτ hlt R' hR's hR't hRl
  generalize hRf : (freeLA (CodeFamily.appendSort t bundleSort) Y Pc l')ᴴ * R' *
    freeRA (CodeFamily.appendSort t bundleSort) Y r' = Rf at hi hlf
  generalize hRb : (freeL Pc l)ᴴ * R * freeR Y r = Rb at hi ⊢
  have h1 := longerFree_pairOnesIns Pc Rf Rb hi
  have E1 : ∀ c, Rf * (tauCol t τ c ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ ρ, passSlice Pc ρ c ⊗ₖ tauCol t τ ρ) * Rb := by
    intro c
    rw [← passLeftAct_pairOnesIns t τ c, show (passLeftAct (F.frameMul t) τ (Pi.single c 1) * pairOnesIns t Lx) ⊗ₖ
        (1 : Matrix Y Y ℂ) = (passLeftAct (F.frameMul t) τ (Pi.single c 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (pairOnesIns t Lx ⊗ₖ (1 : Matrix Y Y ℂ)) by rw [← mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hlf c, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_kronecker_mul, Matrix.mul_one, passLeftAct_pairOnesIns]
  have key : ((Rb ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Lx Y (F.Tup t))
          (Equiv.prodAssoc Lx (F.Tup t) Y) * (τ ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
        (Equiv.prodAssoc Y Lx (F.Tup t)).symm (Equiv.prodAssoc (F.Tup t) Lx Y).symm =
      (Rf * (τ ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix id (Equiv.prodAssoc (F.Tup t) Lx Y).symm := by
    rw [show ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc Lx Y (F.Tup t))
        (Equiv.prodAssoc Lx (F.Tup t) Y) = (((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix
          (Equiv.prodAssoc Lx Y (F.Tup t)) id).submatrix id (Equiv.prodAssoc Lx (F.Tup t) Y) from rfl]
    rw [show (Rb ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * (((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix
          (Equiv.prodAssoc Lx Y (F.Tup t)) id).submatrix id (Equiv.prodAssoc Lx (F.Tup t) Y) =
        ((Rb ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * ((1 : Matrix Lx Lx ℂ) ⊗ₖ F.framePassage Pc t).submatrix
          (Equiv.prodAssoc Lx Y (F.Tup t)) id).submatrix id (Equiv.prodAssoc Lx (F.Tup t) Y) from rfl, ← hi]
    ext ⟨y, ⟨x, r⟩⟩ ⟨c, ⟨x₀, y₀⟩⟩
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id,
      Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [key]
  ext ⟨y, ⟨x, r⟩⟩ ⟨c, ⟨x₀, y₀⟩⟩
  have e := congrFun (congrFun (E1 c) (y, (x, r))) (x₀, y₀)
  have eL : (Rf * (τ ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix id (Equiv.prodAssoc (F.Tup t) Lx Y).symm
      (y, (x, r)) (c, (x₀, y₀)) = (Rf * (tauCol t τ c ⊗ₖ (1 : Matrix Y Y ℂ))) (y, (x, r)) (x₀, y₀) := by
    simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      tauCol, Matrix.of_apply]
  rw [eL, e]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, passSlice, tauCol, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end YB

section Bundle

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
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
    (d := d) hpc)

/-- **Lemma 15.57, a further list algebra with the copying product, a bundle and a string of legs satisfy the
Yang–Baxter relation**: `ℛ` passes the bundle `X̲` by `τ` (Lemma 15.56), the string by `c_{ℛ,T}`, and
`(R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})(τ ⊗ 1) = (1 ⊗ τ)(c_{ℛ,T} ⊗ 1)(1 ⊗ R̲_{X,T})`. -/
theorem bundleLonger_yb {Pt : ℕ} (t : Fin (Pt + 1) → Bool)
    (hm : ∀ z x y : (shoreFamily M).Tup t, (shoreFamily M).frameMul t z (x, y) = if x = z ∧ y = z then 1 else 0)
    (T : List Bool) :
    (((show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t).submatrix
          (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup t))
          (Equiv.prodAssoc B.L ((shoreFamily M).Tup t) (strType q T)) *
        (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ))).submatrix
        (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup t)).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup t) B.L (strType q T)).symm =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i) *
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup t) B.L).symm
          (Equiv.prodAssoc ((shoreFamily M).Tup t) (strType q T) B.L).symm *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T)) := by
  have hLL := longer_lists M xfer roots conj keep positive d bundleSort t hpc B.X B.i B.hi B.hii
  exact codeYB_of_passage (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T) hm
    (longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).Λ.bim.isRightActionOf
    (longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).Λ.bim.isLeftActionOf
    (fun η η' => ((longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi
        B.hii).Λ.bim.comm η' η).symm)
    B.base.Λ.bim.isRightActionOf _ hLL.2.1.1.1 (fun ρ => hLL.1.2.1 (Pi.single ρ 1))
    _ ((longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).isPass T).1
    ((longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).isPass T).2.1
    ((longerPlaceLift M xfer roots conj keep positive d bundleSort t hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).isPass T).2.2.1
    _ (B.base.isPass T).1 (B.base.isPass T).2.1 (hLL.2.2.1 T)

/-- **Lemma 15.57, a coarse label wire, a bundle and a string of legs satisfy the Yang–Baxter relation**: the code
`b` passes the bundle `X̲` by `τ_b` and the string by `c_{b,T}`, and
`(R̲_{X,T} ⊗ 1)(1 ⊗ c_{b,T})(τ_b ⊗ 1) = (1 ⊗ τ_b)(c_{b,T} ⊗ 1)(1 ⊗ R̲_{X,T})`. -/
theorem bundleCode_yb (b : Bool) (T : List Bool) :
    (((show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b]).submatrix
          (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup ![b]))
          (Equiv.prodAssoc B.L ((shoreFamily M).Tup ![b]) (strType q T)) *
        (bundleTau M xfer roots conj keep positive d hpc B.X B.i b ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ))).submatrix
        (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup ![b])).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B.L (strType q T)).symm =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B.X B.i b) *
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) ![b] ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
          (Equiv.prodAssoc (strType q T) ((shoreFamily M).Tup ![b]) B.L).symm
          (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) (strType q T) B.L).symm *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T)) :=
  bundleLonger_yb M xfer roots conj keep positive d B (Pt := 0) ![b] (fun z x y => by
    rw [frameMul_one_number]
    exact if_congr (and_congr Iff.rfl eq_comm) rfl rfl) T

end Bundle

end SymPlGH.Paper.Section15Steps
