module

public import SymPlGH.Paper.Section15StepsBundlesPairBundle
public import SymPlGH.Paper.Section15StepsBundlesLiftRight

/-!
# Section 15.11, Lemma 15.57: the maps `U_X`, `U_Y` for the lifts over the longer lists, in coordinates

On the list algebra `𝒜 = 𝒩 ⊗ ℛ` with further numbers (sorts `appendSort t s`), for a right action of `𝒜` in the form of
the lift over the longer lists (Lemma 15.56: `1 ⊗ ρ` by `1 ⊗ R_ρ`, `η ⊗ 1` through the further lists by `r_X`) and a
left action in the form of the lift at the second numbers (`η ⊗ 1` through a passage `τ`, `1 ⊗ ρ` by `l_Y(ρ) ⊗ 1`),
the maps `U_X`, `U_Y` of `Section15StepsBundlesPairFrobenius` with the vectors `ι = (· ⊗ 𝟙)`:

* `pairOnesIns`: `x ↦ x ⊗ 𝟙`; `tauCol`: `y ↦ τ(δ_a ⊗ y)`;
* `passRightAct_pairOnesIns`, `listRight_pairOnesIns`, `passLeftAct_pairOnesIns`, `kron_one_pairOnesIns`;
* `pairUR_long_apply`: `U_X (x' ⊗ δ_{(a, b)}) = r_X(δ_a) x' ⊗ δ_b`;
* `pairUL_long_apply`: `U_Y (δ_{(a, b)} ⊗ y') = τ(δ_a ⊗ l_Y(δ_b) y')`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Long

variable {F : CodeFamily Bool} {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

private theorem pair_frameProd_ac_tail (z : F.Tup s) (zt : F.Tup t) :
    F.frameProd (CodeFamily.appendSort t s) (F.appendedConst t s (Pi.single z 1)) (tailVec F s t (Pi.single zt 1)) =
      Pi.single (F.tupJoin t s z zt) 1 := by
  funext w'
  rw [← F.tupJoin_tupSplit t s w']
  generalize (F.tupSplit t s w').1 = a
  generalize (F.tupSplit t s w').2 = at₀
  simp only [CodeFamily.frameProd, CodeFamily.appendedConst, tailVec]
  rw [F.sum_tupJoin t s]
  simp only [F.sum_tupJoin t s, F.tupSplit_tupJoin, F.frameMul_appendSort t s]
  have hs : ∀ (x : F.Tup s) (xt : F.Tup t) (y : F.Tup s) (yt : F.Tup t),
      (∑ w, ∑ A, F.frameMul s a (x, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, yt)) *
        (Pi.single z (1 : ℂ) : F.Tup s → ℂ) x * (Pi.single zt (1 : ℂ) : F.Tup t → ℂ) yt =
      if x = z ∧ yt = zt then ∑ w, ∑ A, F.frameMul s a (x, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, yt)
        else 0 := by
    intro x xt y yt
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  simp only [hs, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : ∀ w A, ∑ xt, ∑ y, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) =
      F.frameMul s a (z, w) * F.frameMul t at₀ (A, zt) := by
    intro w A
    rw [Finset.sum_comm]
    have : ∀ y, ∑ xt, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) =
        F.frameMul s a (z, w) * (if w = y then 1 else 0) * F.frameMul t at₀ (A, zt) := by
      intro y
      rw [← sum_tailCross_in F t s w y A, Finset.mul_sum, Finset.sum_mul]
    simp only [this, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc ∑ xt, ∑ y, ∑ w, ∑ A, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt)
      = ∑ w, ∑ A, ∑ xt, ∑ y, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) := by
        rw [tauSum4a]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (∑ w, F.frameMul s a (z, w)) * ∑ A, F.frameMul t at₀ (A, zt) := by
        simp only [e1, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = _ := by
        rw [F.frame_mul_unit s a z, F.frame_unit_mul t at₀ zt]
        by_cases h1 : a = z <;> by_cases h2 : at₀ = zt <;> simp [Pi.single_apply, F.tupJoin_eq_iff t s, h1, h2]

variable {Lx : Type} [Fintype Lx] [DecidableEq Lx]

variable (Lx) in
/-- **`x ↦ x ⊗ 𝟙`**, the unit of the further lists beside `X̲`. -/
def pairOnesIns : Matrix (Lx × F.Tup t) Lx ℂ := Matrix.of fun p x => if p.1 = x then 1 else 0

theorem mul_pairOnesIns_apply {I : Type} (A : Matrix I (Lx × F.Tup t) ℂ) (i : I) (x' : Lx) :
    (A * pairOnesIns t Lx : Matrix I Lx ℂ) i x' = ∑ j : F.Tup t, A i (x', j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [pairOnesIns, mul_ite]

theorem pairOnesIns_mul_apply {I : Type} [Fintype I] (A : Matrix Lx I ℂ) (x : Lx) (j : F.Tup t) (i : I) :
    (pairOnesIns t Lx * A : Matrix (Lx × F.Tup t) I ℂ) (x, j) i = A x i := by
  simp [Matrix.mul_apply, pairOnesIns, ite_mul]

/-- **The unit of the further lists passes the right action of `𝒩` through them**:
`(r_X(δ_a) through ℛ) (x ⊗ 𝟙) = r_X(δ_a) x ⊗ 𝟙`. -/
theorem passRightAct_pairOnesIns (rX : (F.Tup s → ℂ) → Matrix Lx Lx ℂ) (a : F.Tup s) :
    passRightAct F s t rX (Pi.single a 1) * pairOnesIns t Lx = pairOnesIns t Lx * rX (Pi.single a 1) := by
  ext ⟨x, o⟩ x'
  rw [mul_pairOnesIns_apply, pairOnesIns_mul_apply]
  simp only [passRightAct, Matrix.of_apply, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  have e : ∀ w : F.Tup s, ∑ o' : F.Tup t, F.tailCross t s w a o o' * rX (Pi.single w 1) x x' =
      if w = a then rX (Pi.single w 1) x x' else 0 := by
    intro w
    rw [← Finset.sum_mul, sum_tailCross_in F t s w a o]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`1 ⊗ R_{δ_b}` on `x ⊗ 𝟙`** is `x ⊗ δ_b`. -/
theorem listRight_pairOnesIns (b : F.Tup t) :
    ((1 : Matrix Lx Lx ℂ) ⊗ₖ listRight F t (Pi.single b 1)) * pairOnesIns t Lx =
      Matrix.of fun (p : Lx × F.Tup t) (x : Lx) => if p.1 = x ∧ p.2 = b then 1 else 0 := by
  ext ⟨x, o⟩ x'
  rw [mul_pairOnesIns_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, listRight, rightMulM, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : x = x'
  · subst h1
    simp only [ite_true, one_mul, true_and]
    rw [F.frame_unit_mul t o b]
  · simp [h1]

/-- **`U_X` in coordinates**, for a right action in the form of the lift over the longer lists:
`U_X (x' ⊗ δ_{(a, b)}) = r_X(δ_a) x' ⊗ δ_b`. -/
theorem pairUR_long_apply {r : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ}
    (hr : IsRightActionOf (CodeFamily.appendSort t s) r) (rX : (F.Tup s → ℂ) → Matrix Lx Lx ℂ)
    (hrt : ∀ b, r (tailVec F s t (Pi.single b 1)) = (1 : Matrix Lx Lx ℂ) ⊗ₖ listRight F t (Pi.single b 1))
    (hra : ∀ a, r (F.appendedConst t s (Pi.single a 1)) = passRightAct F s t rX (Pi.single a 1))
    (x : Lx) (o : F.Tup t) (x' : Lx) (q : F.Tup (CodeFamily.appendSort t s)) :
    pairUR (CodeFamily.appendSort t s) r (pairOnesIns t Lx) (x, o) (x', q) =
      if o = (F.tupSplit t s q).2 then rX (Pi.single (F.tupSplit t s q).1 1) x x' else 0 := by
  rw [← F.tupJoin_tupSplit t s q]
  generalize (F.tupSplit t s q).1 = a
  generalize (F.tupSplit t s q).2 = b
  rw [F.tupSplit_tupJoin]
  simp only [pairUR, Matrix.of_apply]
  rw [← pair_frameProd_ac_tail s t a b, hr.mul, hra, hrt, Matrix.mul_assoc, passRightAct_pairOnesIns,
    ← Matrix.mul_assoc, listRight_pairOnesIns]
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable {Ly : Type} [Fintype Ly] [DecidableEq Ly]

/-- **The action of `δ_a` through `τ`, on `y ⊗ 𝟙`**, is `τ(δ_a ⊗ y)`. -/
theorem passLeftAct_pairOnesIns (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ) (a : F.Tup s) :
    passLeftAct (F.frameMul s) τ (Pi.single a 1) * pairOnesIns s Ly = tauCol s τ a := by
  ext ⟨y, o⟩ y'
  rw [mul_pairOnesIns_apply]
  simp only [passLeftAct_single_apply, tauCol, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_mul_unit s o, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **`l_Y(ρ) ⊗ 1` on `y ⊗ 𝟙`.** -/
theorem kron_one_pairOnesIns (A : Matrix Ly Ly ℂ) :
    (A ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * pairOnesIns t Ly = pairOnesIns t Ly * A := by
  ext ⟨y, o⟩ y'
  rw [mul_pairOnesIns_apply, pairOnesIns_mul_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`U_Y` in coordinates**, for a left action in the form of the lift at the second numbers (`ℛ = 𝒩`): `η ⊗ 1`
acts through `τ`, `1 ⊗ ρ` by `l_Y(ρ) ⊗ 1`; then `U_Y (δ_{(a, b)} ⊗ y') = τ(δ_a ⊗ l_Y(δ_b) y')`. -/
theorem pairUL_long_apply {l : (F.Tup (CodeFamily.appendSort s s) → ℂ) → Matrix (Ly × F.Tup s) (Ly × F.Tup s) ℂ}
    (hl : IsLeftActionOf (CodeFamily.appendSort s s) l) (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ)
    (lY : (F.Tup s → ℂ) → Matrix Ly Ly ℂ)
    (hla : ∀ a, l (F.appendedConst s s (Pi.single a 1)) = passLeftAct (F.frameMul s) τ (Pi.single a 1))
    (hlt : ∀ b, l (tailVec F s s (Pi.single b 1)) = lY (Pi.single b 1) ⊗ₖ (1 : Matrix (F.Tup s) (F.Tup s) ℂ))
    (p : Ly × F.Tup s) (q : F.Tup (CodeFamily.appendSort s s)) (y' : Ly) :
    pairUL (CodeFamily.appendSort s s) l (pairOnesIns s Ly) p (q, y') =
      (tauCol s τ (F.tupSplit s s q).1 * lY (Pi.single (F.tupSplit s s q).2 1)) p y' := by
  rw [← F.tupJoin_tupSplit s s q]
  generalize (F.tupSplit s s q).1 = a
  generalize (F.tupSplit s s q).2 = b
  rw [F.tupSplit_tupJoin]
  simp only [pairUL, Matrix.of_apply]
  rw [← pair_frameProd_ac_tail s s a b, hl.mul, hla, hlt, Matrix.mul_assoc, kron_one_pairOnesIns, ← Matrix.mul_assoc,
    passLeftAct_pairOnesIns]

end Long

end SymPlGH.Paper.Section15Steps
