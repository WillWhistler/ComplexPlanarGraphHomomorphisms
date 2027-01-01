module

public import SymPlGH.Paper.Section15StepsBundlesPairFrobenius
public import SymPlGH.Paper.Section15StepsBundlesCoarseFree
public import SymPlGH.Paper.Section15StepsBundlesAppend

/-!
# Section 15.11, Lemma 15.57: the product of the lift at the first numbers and the lift at the second

On the list algebra `𝒜 = 𝒪 ⊗ 𝒪'` with two numbers of each kind (sorts `appendSort bundleSort bundleSort`), when the
two coarse codes pass each other by the exchange (`MixedLiteral`, so that `𝒪` is the algebra of the functions on the
pairs of coarse classes), the maps `U_X : X̲ ⊗ 𝒜 → X` and `U_Y : 𝒜 ⊗ Y̲ → Y` of `Section15StepsBundlesPairFrobenius`
have the coordinates `U_X (x' ⊗ δ_q) = r_X(δ_{q₁}) x' ⊗ δ_{q₂}` and `U_Y (δ_q ⊗ y') = τ(δ_{q₁} ⊗ l_Y(δ_{q₂}) y')` for the
lift of `X` at the first numbers and that of `Y` at the second (`Section15StepsBundlesPairLong`). They are
coisometries, and `J : X̲ ⊗ Y̲ → X ⊗_𝒜 Y` is an isometry onto the product over `𝒜` (proof of Lemma 15.57:
`X^♮_1 ⊗_{𝒪 ⊗ 𝒪'} Y^♮_2 = X̲ ⊗ Y̲`, the two missing units inserted).

* `pairUR_grams`, `tauCol`, `tauCol_gram`, `tauCol_sum`, `pairUL_grams`: `U_X`, `U_Y` are coisometries;
* `leftMulM_bundle_point_herm`, `bimod_r_point_herm`, `bimod_l_point_herm`: the points of `𝒪` act self-adjointly;
* `frameMul_bundle4_support`: the product of `𝒪 ⊗ 𝒪'` keeps the first labels at the left and the second at the right;
* `bundleFamP`, `bundleFamQ`, `bundleFam_PQ`, `bundleFam_sum`;
* `bundlePairJ`: **`J^* J = 1` and `J J^* = X ⊗_{𝒪 ⊗ 𝒪'} Y`**.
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


section Grams

variable {F : CodeFamily Bool} {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Lx Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]

/-- **`U_X` is a coisometry and `U_X^* U_X = Π_X`**, when `U_X (x' ⊗ δ_q) = P_{q₁} x' ⊗ δ_{q₂}` for orthogonal
projections `P_a` with the sum `1`. -/
theorem pairUR_grams {UR : Matrix (Lx × F.Tup t) (Lx × F.Tup (CodeFamily.appendSort t s)) ℂ}
    {Pa : F.Tup s → Matrix Lx Lx ℂ}
    (hUR : ∀ x o x' q, UR (x, o) (x', q) = if o = (F.tupSplit t s q).2 then Pa (F.tupSplit t s q).1 x x' else 0)
    (hPP : ∀ a a', Pa a * Pa a' = if a = a' then Pa a else 0) (hPh : ∀ a, (Pa a)ᴴ = Pa a)
    (hPs : ∑ a, Pa a = 1) :
    UR * URᴴ = 1 ∧ URᴴ * UR = pairPiX (CodeFamily.appendSort t s) (fun q => Pa (F.tupSplit t s q).1) := by
  have hP' : ∀ a u v, star (Pa a u v) = Pa a v u := fun a u v => by rw [← Matrix.conjTranspose_apply, hPh]
  constructor
  · ext ⟨x, o⟩ ⟨x2, o2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hUR, apply_ite star,
      star_zero, hP']
    rw [Finset.sum_comm, F.sum_tupJoin t s]
    simp only [F.tupSplit_tupJoin, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e : ∀ a : F.Tup s, ∑ x', Pa a x x' * Pa a x' x2 = Pa a x x2 := by
      intro a
      rw [← Matrix.mul_apply, hPP, if_pos rfl]
    by_cases ho : o2 = o
    · subst ho
      simp only [if_true, e, Matrix.one_apply, Prod.mk.injEq, and_true]
      rw [← Matrix.sum_apply, hPs, Matrix.one_apply]
    · have h1 : (1 : Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ) (x, o) (x2, o2) = 0 := by
        rw [Matrix.one_apply, if_neg]; intro h; exact ho (Prod.mk.inj h).2.symm
      rw [h1]
      simp [ho, show ¬ o = o2 from fun h => ho h.symm]
  · ext ⟨x1, q⟩ ⟨x3, q'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hUR, apply_ite star,
      star_zero, hP', pairPiX, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Matrix.mul_apply, hPP]
    have hq : q = q' ↔ (F.tupSplit t s q).1 = (F.tupSplit t s q').1 ∧ (F.tupSplit t s q).2 = (F.tupSplit t s q').2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← F.tupJoin_tupSplit t s q, ← F.tupJoin_tupSplit t s q', h1, h2]
    by_cases h2 : (F.tupSplit t s q).2 = (F.tupSplit t s q').2 <;>
      by_cases h1 : (F.tupSplit t s q).1 = (F.tupSplit t s q').1 <;> simp [h1, h2, hq, eq_comm]

end Grams

section GramsY

variable {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) {Ly : Type} [Fintype Ly] [DecidableEq Ly]

/-- The column of a passage `τ : ℛ ⊗ Y̲ → Y̲ ⊗ ℛ` at `δ_a`: `y ↦ τ(δ_a ⊗ y)`. -/
def tauCol (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ) (a : F.Tup s) : Matrix (Ly × F.Tup s) Ly ℂ :=
  Matrix.of fun p y => τ p (a, y)

theorem tauCol_gram (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ) (hτ : τᴴ * τ = 1) (a a' : F.Tup s) :
    (tauCol s τ a)ᴴ * tauCol s τ a' = if a = a' then 1 else 0 := by
  ext y y'
  have e := congrFun (congrFun hτ (a, y)) (a', y')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tauCol, Matrix.of_apply, e]
  by_cases h : a = a' <;> by_cases h' : y = y' <;> simp [h, h', Matrix.one_apply]

theorem tauCol_sum (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ) (hτ : τ * τᴴ = 1) :
    ∑ a, tauCol s τ a * (tauCol s τ a)ᴴ = 1 := by
  rw [← hτ]
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, tauCol, Matrix.of_apply,
    Fintype.sum_prod_type]

/-- **`U_Y` is a coisometry and `U_Y^* U_Y = Π_Y`**, when `U_Y (δ_q ⊗ y') = τ(δ_{q₁} ⊗ Q_{q₂} y')` for a unitary `τ`
and orthogonal projections `Q_b` with the sum `1`. -/
theorem pairUL_grams {UL : Matrix (Ly × F.Tup s) (F.Tup (CodeFamily.appendSort s s) × Ly) ℂ}
    {τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ} (hτ : τᴴ * τ = 1 ∧ τ * τᴴ = 1) {Qb : F.Tup s → Matrix Ly Ly ℂ}
    (hUL : ∀ p q y', UL p (q, y') = (tauCol s τ (F.tupSplit s s q).1 * Qb (F.tupSplit s s q).2) p y')
    (hQQ : ∀ b b', Qb b * Qb b' = if b = b' then Qb b else 0) (hQh : ∀ b, (Qb b)ᴴ = Qb b)
    (hQs : ∑ b, Qb b = 1) :
    UL * ULᴴ = 1 ∧ ULᴴ * UL = pairPiY (CodeFamily.appendSort s s) (fun q => Qb (F.tupSplit s s q).2) := by
  constructor
  · have e : UL * ULᴴ = ∑ q, (tauCol s τ (F.tupSplit s s q).1 * Qb (F.tupSplit s s q).2) *
        (tauCol s τ (F.tupSplit s s q).1 * Qb (F.tupSplit s s q).2)ᴴ := by
      ext p p'
      simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hUL]
    rw [e, F.sum_tupJoin s s]
    simp only [F.tupSplit_tupJoin, Matrix.conjTranspose_mul, hQh]
    have e2 : ∀ a b, tauCol s τ a * Qb b * (Qb b * (tauCol s τ a)ᴴ) =
        tauCol s τ a * Qb b * (tauCol s τ a)ᴴ := by
      intro a b
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (tauCol s τ a), hQQ, if_pos rfl]
    have e3 : ∀ a, ∑ b, tauCol s τ a * Qb b * (tauCol s τ a)ᴴ = tauCol s τ a * (tauCol s τ a)ᴴ := by
      intro a
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hQs, Matrix.mul_one]
    simp only [e2, e3]
    exact tauCol_sum s τ hτ.2
  · ext ⟨q, y⟩ ⟨q', y'⟩
    have e : (ULᴴ * UL) (q, y) (q', y') = ((tauCol s τ (F.tupSplit s s q).1 * Qb (F.tupSplit s s q).2)ᴴ *
        (tauCol s τ (F.tupSplit s s q').1 * Qb (F.tupSplit s s q').2)) y y' := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hUL]
    rw [e, Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc (tauCol s τ _)ᴴ, tauCol_gram s τ hτ.1]
    have hq : q = q' ↔ (F.tupSplit s s q).1 = (F.tupSplit s s q').1 ∧ (F.tupSplit s s q).2 = (F.tupSplit s s q').2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← F.tupJoin_tupSplit s s q, ← F.tupJoin_tupSplit s s q', h1, h2]
    simp only [pairPiY, Matrix.of_apply]
    by_cases h1 : (F.tupSplit s s q).1 = (F.tupSplit s s q').1
    · rw [if_pos h1, Matrix.one_mul, hQQ]
      by_cases h2 : (F.tupSplit s s q).2 = (F.tupSplit s s q').2 <;> simp [h1, h2, hq]
    · rw [if_neg h1]
      simp [h1, hq]

end GramsY

section Families

variable {F : CodeFamily Bool} (hM : MixedLiteral F)

include hM in
/-- In `𝒪` the left multiplication by a point is self-adjoint. -/
theorem leftMulM_bundle_point_herm (g : F.Tup bundleSort) :
    (leftMulM (F.frameMul bundleSort) (bpt g))ᴴ = leftMulM (F.frameMul bundleSort) (bpt g) := by
  ext k' k
  simp only [Matrix.conjTranspose_apply, leftMulM, Matrix.of_apply, frameMul_bundleSort hM, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : g = k <;> by_cases h2 : k' = k <;> by_cases h3 : g = k' <;> simp_all <;> exact fun h => h2 h.symm

include hM in
/-- **The right action of a point of `𝒪` on a bimodule wire is self-adjoint.** -/
theorem bimod_r_point_herm {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) X) (g : F.Tup bundleSort) :
    (B.r (bpt g))ᴴ = B.r (bpt g) :=
  B.r_adj _ _ (leftMulM_bundle_point_herm hM g)

include hM in
/-- **The left action of a point of `𝒪` on a bimodule wire is self-adjoint.** -/
theorem bimod_l_point_herm {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) X) (g : F.Tup bundleSort) :
    (B.l (bpt g))ᴴ = B.l (bpt g) :=
  B.l_adj _ _ (leftMulM_bundle_point_herm hM g)

include hM in
/-- **The product of `𝒪 ⊗ 𝒪'` keeps the labels of the first factor at the left and of the second at the right**:
`m(c, (a, b)) ≠ 0` only if `a` and `c` agree on the first numbers and `b` and `c` on the second. -/
theorem frameMul_bundle4_support (c a b : F.Tup (CodeFamily.appendSort bundleSort bundleSort))
    (h : F.frameMul (CodeFamily.appendSort bundleSort bundleSort) c (a, b) ≠ 0) :
    (F.tupSplit bundleSort bundleSort a).1 = (F.tupSplit bundleSort bundleSort c).1 ∧
      (F.tupSplit bundleSort bundleSort b).2 = (F.tupSplit bundleSort bundleSort c).2 := by
  rw [← F.tupJoin_tupSplit bundleSort bundleSort c, ← F.tupJoin_tupSplit bundleSort bundleSort a,
    ← F.tupJoin_tupSplit bundleSort bundleSort b, F.frameMul_appendSort bundleSort bundleSort] at h
  generalize (F.tupSplit bundleSort bundleSort a).1 = x at h ⊢
  generalize (F.tupSplit bundleSort bundleSort c).1 = z at h ⊢
  generalize (F.tupSplit bundleSort bundleSort b).2 = yt at h ⊢
  generalize (F.tupSplit bundleSort bundleSort c).2 = zt at h ⊢
  simp only [frameMul_bundleSort hM] at h
  constructor
  · by_contra hx
    apply h
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun A _ => ?_
    rw [if_neg (fun e => hx e.1), zero_mul, zero_mul]
  · by_contra hy
    apply h
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun A _ => ?_
    rw [if_neg (show ¬(A = zt ∧ yt = zt) from fun e => hy e.2), mul_zero]

end Families

section BundleJ

variable {F : CodeFamily Bool} (hM : MixedLiteral F)
  {Lx Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]

local notation "S4" => CodeFamily.appendSort bundleSort bundleSort

/-- The projections `P_{c₁} ⊗ Q_{c₂}` at the points `c` of `𝒪 ⊗ 𝒪'`. -/
abbrev bundleFamP (rX : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ) (c : F.Tup S4) : Matrix Lx Lx ℂ :=
  rX (bpt (F.tupSplit bundleSort bundleSort c).1)

/-- The projections `Q_{c₂}`. -/
abbrev bundleFamQ (lY : (F.Tup bundleSort → ℂ) → Matrix Ly Ly ℂ) (c : F.Tup S4) : Matrix Ly Ly ℂ :=
  lY (bpt (F.tupSplit bundleSort bundleSort c).2)

include hM in
theorem bundleFam_PQ
    {rX : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} {lY : (F.Tup bundleSort → ℂ) → Matrix Ly Ly ℂ}
    (hr : IsRightActionOf bundleSort rX) (hl : IsLeftActionOf bundleSort lY) (c c' : F.Tup S4) :
    (bundleFamP rX c * bundleFamP rX c') ⊗ₖ (bundleFamQ lY c * bundleFamQ lY c') =
      if c = c' then bundleFamP rX c ⊗ₖ bundleFamQ lY c else 0 := by
  simp only [bundleFamP, bundleFamQ, rightAct_single_mul hM hr, leftAct_single_mul hM hl]
  have hq : c = c' ↔ (F.tupSplit bundleSort bundleSort c).1 = (F.tupSplit bundleSort bundleSort c').1 ∧
      (F.tupSplit bundleSort bundleSort c).2 = (F.tupSplit bundleSort bundleSort c').2 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [← F.tupJoin_tupSplit bundleSort bundleSort c, ← F.tupJoin_tupSplit bundleSort bundleSort c', h1, h2]
  by_cases h1 : (F.tupSplit bundleSort bundleSort c).1 = (F.tupSplit bundleSort bundleSort c').1 <;>
    by_cases h2 : (F.tupSplit bundleSort bundleSort c).2 = (F.tupSplit bundleSort bundleSort c').2 <;>
    simp [h1, h2, hq]

theorem bundleFam_sum {rX : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} {lY : (F.Tup bundleSort → ℂ) → Matrix Ly Ly ℂ}
    (hr : IsRightActionOf bundleSort rX) (hl : IsLeftActionOf bundleSort lY) :
    ∑ c, bundleFamP rX c ⊗ₖ bundleFamQ lY c = 1 := by
  rw [F.sum_tupJoin bundleSort bundleSort]
  simp only [bundleFamP, bundleFamQ, F.tupSplit_tupJoin]
  simp only [const_kron_sum, sum_kron_const]
  rw [rightAct_sum hr, leftAct_sum hl, one_kronecker_one]

end BundleJ

section BundlePairJ

variable {F : CodeFamily Bool} (hM : MixedLiteral F)
  {Lx Ly : Type} [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]
  {r : (F.Tup (CodeFamily.appendSort bundleSort bundleSort) → ℂ) →
    Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ}
  {l : (F.Tup (CodeFamily.appendSort bundleSort bundleSort) → ℂ) →
    Matrix (Ly × F.Tup bundleSort) (Ly × F.Tup bundleSort) ℂ}
  {ιX : Matrix (Lx × F.Tup bundleSort) Lx ℂ} {ιY : Matrix (Ly × F.Tup bundleSort) Ly ℂ}
  {rX : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} {lY : (F.Tup bundleSort → ℂ) → Matrix Ly Ly ℂ}
  {τ : Matrix (Ly × F.Tup bundleSort) (F.Tup bundleSort × Ly) ℂ}

include hM in
/-- **The identification `J : X̲ ⊗ Y̲ → X ⊗_{𝒪 ⊗ 𝒪'} Y` is an isometry onto the product** (proof of Lemma 15.57), for
`U_X (x' ⊗ δ_q) = r_X(δ_{q₁}) x' ⊗ δ_{q₂}` and `U_Y (δ_q ⊗ y') = τ(δ_{q₁} ⊗ l_Y(δ_{q₂}) y')`, `τ` unitary. -/
theorem bundlePairJ (hr : IsRightActionOf (CodeFamily.appendSort bundleSort bundleSort) r)
    (hl : IsLeftActionOf (CodeFamily.appendSort bundleSort bundleSort) l)
    (hrX : IsRightActionOf bundleSort rX) (hlY : IsLeftActionOf bundleSort lY)
    (hrh : ∀ a, (rX (bpt a))ᴴ = rX (bpt a)) (hlh : ∀ b, (lY (bpt b))ᴴ = lY (bpt b))
    (hτ : τᴴ * τ = 1 ∧ τ * τᴴ = 1)
    (hUR : ∀ x o x' q, pairUR (CodeFamily.appendSort bundleSort bundleSort) r ιX (x, o) (x', q) =
      if o = (F.tupSplit bundleSort bundleSort q).2 then rX (bpt (F.tupSplit bundleSort bundleSort q).1) x x' else 0)
    (hUL : ∀ p q y', pairUL (CodeFamily.appendSort bundleSort bundleSort) l ιY p (q, y') =
      (tauCol bundleSort τ (F.tupSplit bundleSort bundleSort q).1 * lY (bpt (F.tupSplit bundleSort bundleSort q).2)) p y') :
    (pairJ _ r l ιX ιY (bundleFamP rX) (bundleFamQ lY))ᴴ * pairJ _ r l ιX ιY (bundleFamP rX) (bundleFamQ lY) = 1 ∧
      pairJ _ r l ιX ιY (bundleFamP rX) (bundleFamQ lY) * (pairJ _ r l ιX ιY (bundleFamP rX) (bundleFamQ lY))ᴴ =
        balanceWith (CodeFamily.appendSort bundleSort bundleSort) r l := by
  obtain ⟨hX, hXX⟩ := pairUR_grams bundleSort bundleSort hUR (rightAct_single_mul hM hrX) hrh (rightAct_sum hrX)
  obtain ⟨hY, hYY⟩ := pairUL_grams bundleSort hτ hUL (leftAct_single_mul hM hlY) hlh (leftAct_sum hlY)
  have hsupp : ∀ c a b, F.frameMul (CodeFamily.appendSort bundleSort bundleSort) c (a, b) ≠ 0 →
      bundleFamP rX c = bundleFamP rX a ∧ bundleFamQ lY c = bundleFamQ lY b := by
    intro c a b h
    obtain ⟨h1, h2⟩ := frameMul_bundle4_support hM c a b h
    simp only [bundleFamP, bundleFamQ, h1, h2, and_self]
  have hPX : ∀ a, bundleFamP rX a * bundleFamP rX a = bundleFamP rX a := fun a => by
    simp only [bundleFamP, rightAct_single_mul hM hrX, ite_true]
  have hQY : ∀ b, bundleFamQ lY b * bundleFamQ lY b = bundleFamQ lY b := fun b => by
    simp only [bundleFamQ, leftAct_single_mul hM hlY, ite_true]
  have hPh : ∀ c, (bundleFamP rX c)ᴴ = bundleFamP rX c := fun c => hrh _
  have hQh : ∀ c, (bundleFamQ lY c)ᴴ = bundleFamQ lY c := fun c => hlh _
  exact ⟨pairJ_isometry hXX hYY hPX hQY hPh hQh (bundleFam_PQ hM hrX hlY) (bundleFam_sum hrX hlY) hsupp,
    pairJ_range hr hl hX hY hXX hYY hPh hQh (bundleFam_PQ hM hrX hlY) hsupp⟩

end BundlePairJ

end SymPlGH.Paper.Section15Steps
