module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the lifts of maps

For two objects `X`, `X'` with their lifts at the place, given by `φ : X ⊗ M → M ⊗_𝒩 X^♮`,
`ψ : X^♮ ⊗_𝒩 H → H ⊗ X` and the same for `X'`, a map `f : X → X'` that commutes with the passages through the
host, `D_{X'} (f ⊗ 1) = (1 ⊗ f) D_X` with `D = (1_M ⊗ ψ)(φ ⊗ 1_H)` (60b), has exactly one lift: the map of
bimodules `f^♮ = m⁻¹ ∂_M (φ' (f ⊗ 1) φ^*)` with `φ' (f ⊗ 1) = (1 ⊗ f^♮) φ` and `ψ' (f^♮ ⊗ 1) = (1 ⊗ f) ψ`.
The legs are cancelled by their partial traces with the constants `m`, `m'` (Lemma 15.40).

* `ptrL_one_kron_mul`, `ptrL_mul_one_kron`, `ptrR_kron_one_mul`, `ptrR_mul_kron_one`: partial traces against
  maps of the other factor.
* `cancel_phi`, `cancel_psi`: `(1 ⊗ Δ) φ` determines `Δ`, and `ψ' (Δ ⊗ 1)` determines `Δ`.
* `liftOfMap`, `liftOfMap_spec`: the lift of a map, from the naturality through the host, read entrywise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ht Xo Xo' L L' : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype L] [DecidableEq L]
  [Fintype L'] [DecidableEq L']

/-! ### Partial traces against maps of the other factor -/

theorem ptrL_one_kron_mul {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype W]
    (A : Matrix W Y ℂ) (V : Matrix (Mt × Y) (Mt × Z) ℂ) :
    ptrL ((1 : Matrix Mt Mt ℂ) ⊗ₖ A * V) = A * ptrL V := by
  ext i j
  simp only [ptrL, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

theorem ptrL_mul_one_kron {Y Z W : Type} [Fintype Y] [Fintype Z] [DecidableEq Z] [Fintype W]
    (V : Matrix (Mt × W) (Mt × Y) ℂ) (A : Matrix Y Z ℂ) :
    ptrL (V * ((1 : Matrix Mt Mt ℂ) ⊗ₖ A)) = ptrL V * A := by
  ext i j
  simp only [ptrL, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul]

theorem ptrR_kron_one_mul {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype W]
    (A : Matrix W Y ℂ) (V : Matrix (Y × Ht) (Z × Ht) ℂ) :
    ptrR (A ⊗ₖ (1 : Matrix Ht Ht ℂ) * V) = A * ptrR V := by
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

theorem ptrR_mul_kron_one {Y Z W : Type} [Fintype Y] [Fintype Z] [DecidableEq Z] [Fintype W]
    (V : Matrix (W × Ht) (Y × Ht) ℂ) (A : Matrix Y Z ℂ) :
    ptrR (V * (A ⊗ₖ (1 : Matrix Ht Ht ℂ))) = ptrR V * A := by
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul]

/-! ### Cancelling a leg -/

/-- **`(1 ⊗ Δ) φ` determines `Δ`** when `∂_M (φ φ^*) = m 1`, `m ≠ 0`. -/
theorem cancel_phi {Lo : Type} [Fintype Lo] (φ : Matrix (Mt × L) (Xo × Mt) ℂ) (m : ℂ) (hm : m ≠ 0)
    (htr : ptrL (φ * φᴴ) = m • 1) {Δ Δ' : Matrix Lo L ℂ}
    (h : (1 : Matrix Mt Mt ℂ) ⊗ₖ Δ * φ = (1 : Matrix Mt Mt ℂ) ⊗ₖ Δ' * φ) : Δ = Δ' := by
  have e : m • Δ = m • Δ' := by
    have k := congrArg (fun A => ptrL (A * φᴴ)) h
    simp only [Matrix.mul_assoc, ptrL_one_kron_mul, htr, Matrix.mul_smul, Matrix.mul_one] at k
    exact k
  exact smul_right_injective _ hm e

/-- **`ψ' (Δ ⊗ 1)` determines `Δ`** when `∂^H (ψ'^* ψ') = m' 1`, `m' ≠ 0`. -/
theorem cancel_psi {Lo : Type} [Fintype Lo] [DecidableEq Lo] (ψ' : Matrix (Ht × Xo') (L' × Ht) ℂ) (m' : ℂ)
    (hm' : m' ≠ 0) (htr : ptrR (ψ'ᴴ * ψ') = m' • 1) {Δ Δ' : Matrix L' Lo ℂ}
    (h : ψ' * (Δ ⊗ₖ (1 : Matrix Ht Ht ℂ)) = ψ' * (Δ' ⊗ₖ (1 : Matrix Ht Ht ℂ))) : Δ = Δ' := by
  have e : m' • Δ = m' • Δ' := by
    have k := congrArg (fun A => ptrR (ψ'ᴴ * A)) h
    simp only [← Matrix.mul_assoc, ptrR_mul_kron_one, htr, Matrix.smul_mul, Matrix.one_mul] at k
    exact k
  exact smul_right_injective _ hm' e

/-! ### The lift of a map -/

theorem sum_three_out {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid R] (t : A → B → C → R) :
    ∑ a, ∑ b, ∑ c, t a b c = ∑ b, ∑ c, ∑ a, t a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem sum_four_out {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (t : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, t a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, t a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

/-- **The lift of a map**: `f^♮ = m⁻¹ ∂_M (α φ^*)`, `α = φ' (f ⊗ 1)`. -/
def liftOfMap (φ : Matrix (Mt × L) (Xo × Mt) ℂ) (α : Matrix (Mt × L') (Xo × Mt) ℂ) (m : ℂ) : Matrix L' L ℂ :=
  m⁻¹ • ptrL (α * φᴴ)

/-- **The key equation**: the naturality through the host, `∑_{l'} ψ' α = ∑_l β φ` entrywise, gives
`∑_{l'} (ψ'^* ψ') (α φ^*) = ∑_l (ψ'^* β) (φ φ^*)` entrywise. -/
theorem liftOfMap_key (φ : Matrix (Mt × L) (Xo × Mt) ℂ) (ψ' : Matrix (Ht × Xo') (L' × Ht) ℂ)
    (α : Matrix (Mt × L') (Xo × Mt) ℂ) (β : Matrix (Ht × Xo') (L × Ht) ℂ)
    (hnat : ∀ (a : Mt) (h : Ht) (x' : Xo') (x₀ : Xo) (a₀ : Mt) (h₀ : Ht),
      ∑ l', ψ' (h, x') (l', h₀) * α (a, l') (x₀, a₀) = ∑ l, β (h, x') (l, h₀) * φ (a, l) (x₀, a₀))
    (l₂ : L') (h₁ h₀ : Ht) (a a₃ : Mt) (l₃ : L) :
    ∑ l', (ψ'ᴴ * ψ') (l₂, h₁) (l', h₀) * (α * φᴴ) (a, l') (a₃, l₃) =
      ∑ l, (ψ'ᴴ * β) (l₂, h₁) (l, h₀) * (φ * φᴴ) (a, l) (a₃, l₃) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_out (A := L') (B := Xo) (C := Mt) (D := Ht) (E := Xo'),
    sum_four_out (A := L) (B := Xo) (C := Mt) (D := Ht) (E := Xo')]
  refine Finset.sum_congr rfl fun (x₀ : Xo) _ => Finset.sum_congr rfl fun (a₀ : Mt) _ =>
    Finset.sum_congr rfl fun (h : Ht) _ => Finset.sum_congr rfl fun (x' : Xo') _ => ?_
  have e := hnat a h x' x₀ a₀ h₀
  calc ∑ l', star (ψ' (h, x') (l₂, h₁)) * ψ' (h, x') (l', h₀) * (α (a, l') (x₀, a₀) * star (φ (a₃, l₃) (x₀, a₀)))
      = star (ψ' (h, x') (l₂, h₁)) * star (φ (a₃, l₃) (x₀, a₀)) *
          ∑ l', ψ' (h, x') (l', h₀) * α (a, l') (x₀, a₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = star (ψ' (h, x') (l₂, h₁)) * star (φ (a₃, l₃) (x₀, a₀)) *
          ∑ l, β (h, x') (l, h₀) * φ (a, l) (x₀, a₀) := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The lift of a map, its two clauses**: from the naturality through the host (entrywise, `hnat`), with
`α = φ' (f ⊗ 1)` fixed by `φ^* φ` on the right, `β = (1 ⊗ f) ψ` fixed by `ψ' ψ'^*` on the left, `φ`, `ψ'` partial
isometries and the two legs cancelled by `m`, `m'`: `α = (1 ⊗ f^♮) φ` and `ψ' (f^♮ ⊗ 1) = β`. -/
theorem liftOfMap_spec_gen (φ : Matrix (Mt × L) (Xo × Mt) ℂ) (ψ' : Matrix (Ht × Xo') (L' × Ht) ℂ)
    (α : Matrix (Mt × L') (Xo × Mt) ℂ) (β : Matrix (Ht × Xo') (L × Ht) ℂ) (m m' : ℂ) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (htrφ : ptrL (φ * φᴴ) = m • 1) (Pb : Matrix L' L' ℂ) (htrψ : ptrR (ψ'ᴴ * ψ') = m' • Pb)
    (hPα : (1 : Matrix Mt Mt ℂ) ⊗ₖ Pb * α = α)
    (hφ : φ * φᴴ * φ = φ) (hψ : ψ' * ψ'ᴴ * ψ' = ψ') (hα : α * (φᴴ * φ) = α) (hβ : ψ' * ψ'ᴴ * β = β)
    (hnat : ∀ (a : Mt) (h : Ht) (x' : Xo') (x₀ : Xo) (a₀ : Mt) (h₀ : Ht),
      ∑ l', ψ' (h, x') (l', h₀) * α (a, l') (x₀, a₀) = ∑ l, β (h, x') (l, h₀) * φ (a, l) (x₀, a₀)) :
    α = (1 : Matrix Mt Mt ℂ) ⊗ₖ liftOfMap φ α m * φ ∧
      ψ' * (liftOfMap φ α m ⊗ₖ (1 : Matrix Ht Ht ℂ)) = β := by
  set g := α * φᴴ with hg
  set k := ψ'ᴴ * β with hk
  set fl := liftOfMap φ α m with hfl
  have key := liftOfMap_key φ ψ' α β hnat
  -- (E1): `ψ'^* ψ' (∂_M g ⊗ 1) = m k`
  have E1 : ψ'ᴴ * ψ' * (ptrL g ⊗ₖ (1 : Matrix Ht Ht ℂ)) = m • k := by
    ext ⟨l₂, h₁⟩ ⟨l₃, h₀⟩
    have e : ∀ l, ∑ a, (φ * φᴴ) (a, l) (a, l₃) = m * (if l = l₃ then 1 else 0) := fun l => by
      have := congrFun (congrFun htrφ l) l₃
      simpa [ptrL, Matrix.one_apply] using this
    calc (ψ'ᴴ * ψ' * (ptrL g ⊗ₖ (1 : Matrix Ht Ht ℂ))) (l₂, h₁) (l₃, h₀)
        = ∑ a, ∑ l', (ψ'ᴴ * ψ') (l₂, h₁) (l', h₀) * g (a, l') (a, l₃) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, ptrL, Matrix.of_apply, Finset.mul_sum]
          exact Finset.sum_comm (f := fun (l' : L') (a : Mt) =>
            (ψ'ᴴ * ψ') (l₂, h₁) (l', h₀) * g (a, l') (a, l₃))
      _ = ∑ a, ∑ l, k (l₂, h₁) (l, h₀) * (φ * φᴴ) (a, l) (a, l₃) :=
          Finset.sum_congr rfl fun a _ => key l₂ h₁ h₀ a a l₃
      _ = ∑ l, k (l₂, h₁) (l, h₀) * (m * (if l = l₃ then 1 else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum, e]
      _ = (m • k) (l₂, h₁) (l₃, h₀) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Matrix.smul_apply, smul_eq_mul]
          ring
  -- `k = ψ'^* ψ' (f^♮ ⊗ 1)`
  have hk1 : k = ψ'ᴴ * ψ' * (fl ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
    rw [hfl, liftOfMap, Matrix.smul_kronecker, Matrix.mul_smul, ← hg, E1, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have hPg : (1 : Matrix Mt Mt ℂ) ⊗ₖ Pb * g = g := by rw [hg, ← Matrix.mul_assoc, hPα]
  have hPfl : Pb * fl = fl := by
    rw [hfl, liftOfMap, Matrix.mul_smul, ← ptrL_one_kron_mul, ← Matrix.mul_assoc, hPα]
  have hptrk : ptrR k = m' • fl := by
    rw [hk1, ptrR_mul_kron_one, htrψ, Matrix.smul_mul, hPfl]
  -- (E2): `(1 ⊗ ∂^H k) φ φ^* = m' g`
  have E2 : (1 : Matrix Mt Mt ℂ) ⊗ₖ ptrR k * (φ * φᴴ) = m' • g := by
    rw [← hPg]
    ext ⟨a, l₂⟩ ⟨a₃, l₃⟩
    have e : ∀ l', ∑ h₀, (ψ'ᴴ * ψ') (l₂, h₀) (l', h₀) = m' * Pb l₂ l' := fun l' => by
      have := congrFun (congrFun htrψ l₂) l'
      simpa [ptrR] using this
    calc ((1 : Matrix Mt Mt ℂ) ⊗ₖ ptrR k * (φ * φᴴ)) (a, l₂) (a₃, l₃)
        = ∑ h₀, ∑ l, k (l₂, h₀) (l, h₀) * (φ * φᴴ) (a, l) (a₃, l₃) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ptrR,
            Matrix.of_apply, Finset.sum_mul]
          exact Finset.sum_comm (f := fun (l : L) (h₀ : Ht) => k (l₂, h₀) (l, h₀) * (φ * φᴴ) (a, l) (a₃, l₃))
      _ = ∑ h₀, ∑ l', (ψ'ᴴ * ψ') (l₂, h₀) (l', h₀) * g (a, l') (a₃, l₃) :=
          Finset.sum_congr rfl fun h₀ _ => (key l₂ h₀ h₀ a a₃ l₃).symm
      _ = ∑ l', (m' * Pb l₂ l') * g (a, l') (a₃, l₃) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [← Finset.sum_mul, e]
      _ = (m' • ((1 : Matrix Mt Mt ℂ) ⊗ₖ Pb * g)) (a, l₂) (a₃, l₃) := by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
            Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hg1 : g = (1 : Matrix Mt Mt ℂ) ⊗ₖ fl * (φ * φᴴ) := by
    rw [hptrk, Matrix.kronecker_smul, Matrix.smul_mul] at E2
    exact (smul_right_injective _ hm' E2).symm
  refine ⟨?_, ?_⟩
  · calc α = α * (φᴴ * φ) := hα.symm
      _ = g * φ := by rw [hg, Matrix.mul_assoc]
      _ = (1 : Matrix Mt Mt ℂ) ⊗ₖ fl * φ := by rw [hg1, Matrix.mul_assoc, hφ]
  · calc ψ' * (fl ⊗ₖ (1 : Matrix Ht Ht ℂ)) = ψ' * ψ'ᴴ * ψ' * (fl ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by rw [hψ]
      _ = ψ' * k := by rw [hk1]; simp only [Matrix.mul_assoc]
      _ = β := by rw [hk, ← Matrix.mul_assoc, hβ]

theorem liftOfMap_spec (φ : Matrix (Mt × L) (Xo × Mt) ℂ) (ψ' : Matrix (Ht × Xo') (L' × Ht) ℂ)
    (α : Matrix (Mt × L') (Xo × Mt) ℂ) (β : Matrix (Ht × Xo') (L × Ht) ℂ) (m m' : ℂ) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (htrφ : ptrL (φ * φᴴ) = m • 1) (htrψ : ptrR (ψ'ᴴ * ψ') = m' • 1)
    (hφ : φ * φᴴ * φ = φ) (hψ : ψ' * ψ'ᴴ * ψ' = ψ') (hα : α * (φᴴ * φ) = α) (hβ : ψ' * ψ'ᴴ * β = β)
    (hnat : ∀ (a : Mt) (h : Ht) (x' : Xo') (x₀ : Xo) (a₀ : Mt) (h₀ : Ht),
      ∑ l', ψ' (h, x') (l', h₀) * α (a, l') (x₀, a₀) = ∑ l, β (h, x') (l, h₀) * φ (a, l) (x₀, a₀)) :
    α = (1 : Matrix Mt Mt ℂ) ⊗ₖ liftOfMap φ α m * φ ∧
      ψ' * (liftOfMap φ α m ⊗ₖ (1 : Matrix Ht Ht ℂ)) = β :=
  liftOfMap_spec_gen φ ψ' α β m m' hm hm' htrφ 1 htrψ (by rw [Matrix.one_kronecker_one, Matrix.one_mul])
    hφ hψ hα hβ hnat

/-! ### Pointwise forms and the cancellation of two encodings -/

theorem phi_clause_apply {Lo Lo' Xa Xb : Type} [Fintype Lo] [DecidableEq Lo] [Fintype Lo'] [DecidableEq Lo']
    [Fintype Xa] [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb]
    {φ : Matrix (Mt × Lo) (Xa × Mt) ℂ} {φ' : Matrix (Mt × Lo') (Xb × Mt) ℂ} {f : Matrix Xb Xa ℂ} {fl : Matrix Lo' Lo ℂ}
    (h : φ' * (f ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (1 : Matrix Mt Mt ℂ) ⊗ₖ fl * φ) (a : Mt) (x' : Lo') (ξ : Xa) (a₀ : Mt) :
    ∑ ξ₁, φ' (a, x') (ξ₁, a₀) * f ξ₁ ξ = ∑ l, fl x' l * φ (a, l) (ξ, a₀) := by
  have e := congrFun (congrFun h (a, x')) (ξ, a₀)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  exact e

theorem psi_clause_apply {Lo Lo' Xa Xb : Type} [Fintype Lo] [DecidableEq Lo] [Fintype Lo'] [DecidableEq Lo']
    [Fintype Xa] [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb]
    {ψ : Matrix (Ht × Xa) (Lo × Ht) ℂ} {ψ' : Matrix (Ht × Xb) (Lo' × Ht) ℂ} {f : Matrix Xb Xa ℂ} {fl : Matrix Lo' Lo ℂ}
    (h : ψ' * (fl ⊗ₖ (1 : Matrix Ht Ht ℂ)) = (1 : Matrix Ht Ht ℂ) ⊗ₖ f * ψ) (h₀ : Ht) (x' : Xb) (l : Lo) (h₁ : Ht) :
    ∑ l', ψ' (h₀, x') (l', h₁) * fl l' l = ∑ ξ, f x' ξ * ψ (h₀, ξ) (l, h₁) := by
  have e := congrFun (congrFun h (h₀, x')) (l, h₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  exact e

theorem nat_apply {R Cc Xa Xb : Type} [Fintype R] [DecidableEq R] [Fintype Cc] [DecidableEq Cc]
    [Fintype Xa] [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb]
    {Dm : Matrix (R × Xa) (Xa × Cc) ℂ} {Dm' : Matrix (R × Xb) (Xb × Cc) ℂ} {f : Matrix Xb Xa ℂ}
    (h : Dm' * (f ⊗ₖ (1 : Matrix Cc Cc ℂ)) = (1 : Matrix R R ℂ) ⊗ₖ f * Dm) (r : R) (x' : Xb) (x : Xa) (c : Cc) :
    ∑ ξ, Dm' (r, x') (ξ, c) * f ξ x = ∑ y, f x' y * Dm (r, y) (x, c) := by
  have e := congrFun (congrFun h (r, x')) (x, c)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  exact e

/-- **Two encodings that are multiples of isometries cancel**: `(1 ⊗ B) X (A^* ⊗ 1) = (1 ⊗ B) Y (A^* ⊗ 1)` gives
`X = Y` when `B^* B = λ`, `A^* A = λ`, `λ ≠ 0`. -/
theorem cancel_encodings {U W W' La Lb : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] [Fintype La] [DecidableEq La] [Fintype Lb] [DecidableEq Lb]
    (A : Matrix W La ℂ) (B : Matrix W' Lb ℂ) (lam : ℂ) (hlam : lam ≠ 0) (hA : Aᴴ * A = lam • 1) (hB : Bᴴ * B = lam • 1)
    {X₁ X₂ : Matrix (U × Lb) (La × U) ℂ}
    (h : (1 : Matrix U U ℂ) ⊗ₖ B * X₁ * (Aᴴ ⊗ₖ (1 : Matrix U U ℂ)) =
      (1 : Matrix U U ℂ) ⊗ₖ B * X₂ * (Aᴴ ⊗ₖ (1 : Matrix U U ℂ))) : X₁ = X₂ := by
  have key : ∀ X : Matrix (U × Lb) (La × U) ℂ,
      (1 : Matrix U U ℂ) ⊗ₖ Bᴴ * ((1 : Matrix U U ℂ) ⊗ₖ B * X * (Aᴴ ⊗ₖ (1 : Matrix U U ℂ))) * (A ⊗ₖ (1 : Matrix U U ℂ)) =
        (lam * lam) • X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hA, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_kronecker_one, Matrix.mul_one, smul_smul]
  have e := congrArg (fun Z => (1 : Matrix U U ℂ) ⊗ₖ Bᴴ * Z * (A ⊗ₖ (1 : Matrix U U ℂ))) h
  simp only [key] at e
  exact smul_right_injective _ (mul_ne_zero hlam hlam) e

end Generic


section Hetero

variable {F : SymPlGH.Evaluation.Frames.CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)
  {X X₁ X₂ : Type} [Fintype X] [DecidableEq X] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- A map between the second factors that carries one left action to the other passes the products over `𝒩`. -/
theorem balanceWith_hetero_right (rX : (F.Tup sort → ℂ) → Matrix X X ℂ) (l₁ : (F.Tup sort → ℂ) → Matrix X₁ X₁ ℂ)
    (l₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ) (g : Matrix X₂ X₁ ℂ) (hg : ∀ η, g * l₁ η = l₂ η * g) :
    balanceWith sort rX l₂ * ((1 : Matrix X X ℂ) ⊗ₖ g) = ((1 : Matrix X X ℂ) ⊗ₖ g) * balanceWith sort rX l₁ := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hg, Matrix.one_mul, Matrix.mul_one]

/-- A map between the first factors that carries one right action to the other passes the products over `𝒩`. -/
theorem balanceWith_hetero_left (r₁ : (F.Tup sort → ℂ) → Matrix X₁ X₁ ℂ) (r₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ)
    (lX : (F.Tup sort → ℂ) → Matrix X X ℂ) (g : Matrix X₂ X₁ ℂ) (hg : ∀ η, g * r₁ η = r₂ η * g) :
    balanceWith sort r₂ lX * (g ⊗ₖ (1 : Matrix X X ℂ)) = (g ⊗ₖ (1 : Matrix X X ℂ)) * balanceWith sort r₁ lX := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hg, Matrix.one_mul, Matrix.mul_one]

/-- **The adjoint of a map of bimodules is a map of bimodules.** -/
theorem bimodHom_adjoint {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {B₁ : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L₁}
    {B₂ : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L₂} {g : Matrix L₂ L₁ ℂ}
    (hg : BimodHom sort B₁ B₂ g) : BimodHom sort B₂ B₁ gᴴ := by
  intro η
  obtain ⟨θ, hθ⟩ := listLeft_star F sort η
  have l₁ : (B₁.l θ)ᴴ = B₁.l η := by rw [← B₁.l_adj η θ hθ, conjTranspose_conjTranspose]
  have l₂ : (B₂.l θ)ᴴ = B₂.l η := by rw [← B₂.l_adj η θ hθ, conjTranspose_conjTranspose]
  have r₁ : (B₁.r θ)ᴴ = B₁.r η := by rw [← B₁.r_adj η θ hθ, conjTranspose_conjTranspose]
  have r₂ : (B₂.r θ)ᴴ = B₂.r η := by rw [← B₂.r_adj η θ hθ, conjTranspose_conjTranspose]
  have kl := congrArg conjTranspose (hg θ).1
  have kr := congrArg conjTranspose (hg θ).2
  simp only [conjTranspose_mul, l₁, l₂, r₁, r₂] at kl kr
  exact ⟨kl.symm, kr.symm⟩

end Hetero

section Shores

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- The size `m = |S| |T| / q` of the fine class pair: the trace of the legs against the basis, and `ev ev^*`. -/
abbrev legSize (_M : pair.ShoreMatrices C finite charts) : ℂ := (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹

/-- **The legs at a place**: idempotent, with the traces `m` against the basis of `𝒩`, and `ev ev^* = m`. -/
theorem isPlace_legs (hpc : IsPlace M sort pc) :
    legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc ∧
    legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc ∧
    (∀ e, (legMs (q := q) sort pc *
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single e 1)).trace = legSize M) ∧
    (∀ e, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single e 1) *
      legHs (shoreKindCharts M) sort pc).trace = legSize M) ∧
    legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = legSize M • 1 := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  refine ⟨adjLeft_place_idem sort fa fb, adjRight_place_idem sort _ fa fb,
    legM_trace_shore M sort lnum rnum hl hr a b ha hb, legH_trace_shore M sort lnum rnum hl hr a b ha hb, ?_⟩
  rw [(legCap_gram_shore M sort lnum rnum hl hr a b ha hb).1]
  push_cast
  rfl

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem lift_ptrL_phi (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    ptrL (Y.Λ.φ * Y.Λ.φᴴ) = legSize M • 1 := by
  rw [Y.Λ.φ_range]
  exact ptrL_balance sort _ _ Y.Λ.bim.isLeftActionOf _ (isPlace_legs hpc).2.2.1

theorem lift_ptrR_psi (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    ptrR (Y.Λ.ψᴴ * Y.Λ.ψ) = legSize M • 1 := by
  rw [Y.Λ.ψ_source]
  exact ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ (isPlace_legs hpc).2.2.2.1

theorem lift_phi_partial (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ = Y.Λ.φ :=
  fixed_of_partialIsometry _ (by rw [Y.Λ.φ_source, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (isPlace_legs hpc).1])

theorem lift_psi_partial (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.ψ * Y.Λ.ψᴴ * Y.Λ.ψ = Y.Λ.ψ := by
  have h := fixed_of_partialIsometry Y.Λ.ψᴴ (by
    rw [conjTranspose_conjTranspose, Y.Λ.ψ_range, ← mul_kronecker_mul, Matrix.one_mul, (isPlace_legs hpc).2.1])
  have e := congrArg conjTranspose h
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using e

/-- The entries of the passage through the host, `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)` (60b). -/
theorem liftHostPass_apply (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (a : Gm) (h : Gh) (x' x : Xo) (a₀ : Gm) (h₀ : Gh) :
    liftHostPass (M := M) (sort := sort) cX ((a, h), x') (x, (a₀, h₀)) =
      ∑ l, Y.Λ.ψ (h, x') (l, h₀) * Y.Λ.φ (a, l) (x, a₀) := by
  rw [liftHostPass_eq Y hP]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, ite_mul, mul_ite, one_mul,
    zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

/-- **The naturality through the host, entrywise**: `D_{X'} (f ⊗ 1) = (1 ⊗ f) D_X` read through (60b). -/
theorem liftHost_nat (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX')
    (f : Matrix Xo' Xo ℂ)
    (hD : liftHostPass (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPass (M := M) (sort := sort) cX)
    (a : Gm) (h : Gh) (x' : Xo') (x₀ : Xo) (a₀ : Gm) (h₀ : Gh) :
    ∑ l', Y'.Λ.ψ (h, x') (l', h₀) * (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (a, l') (x₀, a₀) =
      ∑ l, (((1 : Matrix Gh Gh ℂ) ⊗ₖ f) * Y.Λ.ψ) (h, x') (l, h₀) * Y.Λ.φ (a, l) (x₀, a₀) := by
  have e := congrFun (congrFun hD ((a, h), x')) (x₀, (a₀, h₀))
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, liftHostPass_apply hP Y,
    liftHostPass_apply hP Y'] at e
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul] at e ⊢
  rw [Finset.sum_comm] at e
  convert e using 2 with l _ <;> first
    | (refine Finset.sum_congr rfl fun _ _ => ?_; ring)
    | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; ring)

theorem kron_one_comm {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
    [DecidableEq A'] [Fintype B'] [DecidableEq B'] (f : Matrix A' A ℂ) (g : Matrix B' B ℂ) :
    f ⊗ₖ (1 : Matrix B' B' ℂ) * ((1 : Matrix A A ℂ) ⊗ₖ g) = (1 : Matrix A' A' ℂ) ⊗ₖ g * (f ⊗ₖ (1 : Matrix B B ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **The lift of a map that commutes with the passages through the host** (L2): `f^♮ = m⁻¹ ∂_M (φ' (f ⊗ 1) φ^*)`
is a lift of `f`. -/
theorem isLiftOf_liftOfMap (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (hD : liftHostPass (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPass (M := M) (sort := sort) cX) :
    IsLiftOf Y Y' f (liftOfMap Y.Λ.φ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (legSize M)) := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set fl := liftOfMap Y.Λ.φ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (legSize M) with hfl
  have hφ'P : Y'.Λ.φ * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ legMs (q := q) sort pc) = Y'.Λ.φ := by
    rw [← Y'.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y']
  have hQψ : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
    rw [← Y.Λ.ψ_range, lift_psi_partial hpc Y]
  have hα : Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Y.Λ.φᴴ * Y.Λ.φ) = Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [Y.Λ.φ_source, Matrix.mul_assoc, kron_one_comm, ← Matrix.mul_assoc, hφ'P]
  have hβ : Y'.Λ.ψ * Y'.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) = (1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ := by
    rw [Y'.Λ.ψ_range, ← Matrix.mul_assoc, kron_one_comm, Matrix.mul_assoc, hQψ]
  obtain ⟨hc1, hc2⟩ := liftOfMap_spec Y.Λ.φ Y'.Λ.ψ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) (legSize M) (legSize M) hm hm (lift_ptrL_phi hpc Y) (lift_ptrR_psi hpc Y')
    (lift_phi_partial hpc Y) (lift_psi_partial hpc Y') hα hβ (liftHost_nat hP Y Y' f hD)
  rw [← hfl] at hc1 hc2
  refine ⟨fun η => ⟨?_, ?_⟩, hc1, hc2⟩
  · refine cancel_psi Y'.Λ.ψ (legSize M) hm (lift_ptrR_psi hpc Y') ?_
    have e1 : (fl * Y.Λ.bim.l η) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
        (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (Y'.Λ.bim.l η * fl) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
        (Y'.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hl : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
    have hl' : Y'.Λ.ψ * (Y'.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ := Y'.Λ.ψ_left η
    rw [e1, e2]
    conv_lhs => rw [← Matrix.mul_assoc, hc2, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, ← kron_one_comm,
      Matrix.mul_assoc, ← hc2, ← Matrix.mul_assoc, ← hl', Matrix.mul_assoc]
  · refine cancel_phi Y.Λ.φ (legSize M) hm (lift_ptrL_phi hpc Y) ?_
    have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl * Y.Λ.bim.r η) =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (Y'.Λ.bim.r η * fl) =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y'.Λ.bim.r η) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r η * Y.Λ.φ := Y.Λ.φ_right η
    have hr' : Y'.Λ.φ * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y'.Λ.bim.r η * Y'.Λ.φ := Y'.Λ.φ_right η
    rw [e1, e2]
    conv_lhs => rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, ← hc1, Matrix.mul_assoc, kron_one_comm,
      ← Matrix.mul_assoc, hr', Matrix.mul_assoc, hc1]
    rw [Matrix.mul_assoc]

/-- **A lift of a map is unique** (L2). -/
theorem isLiftOf_unique (hpc : IsPlace M sort pc) {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl fl' : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) (h' : IsLiftOf Y Y' f fl') : fl = fl' :=
  cancel_phi Y.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y) (h.2.1.symm.trans h'.2.1)

/-- **Lifting respects adjoints** (L2): the adjoint of a lift of `f` is a lift of `f^*`. -/
theorem isLiftOf_adjoint (hpc : IsPlace M sort pc) {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) : IsLiftOf Y' Y fᴴ flᴴ := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨hb, hc1, hc2⟩ := h
  have hbA := bimodHom_adjoint sort hb
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y]
  have hQψ : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ = Y'.Λ.ψ := by
    rw [← Y'.Λ.ψ_range, lift_psi_partial hpc Y']
  have hc1A : (fᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * Y'.Λ.φᴴ = Y.Λ.φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ) := by
    have k := congrArg conjTranspose hc1
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have hc2A : (flᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y'.Λ.ψᴴ = Y.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ fᴴ) := by
    have k := congrArg conjTranspose hc2
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have hQψ' : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ = Y'.Λ.ψ := hQψ
  refine ⟨hbA, ?_, ?_⟩
  · conv_lhs => rw [← hφP, Matrix.mul_assoc, ← kron_one_comm, ← Y'.Λ.φ_source, ← Matrix.mul_assoc (fᴴ ⊗ₖ _), hc1A,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.Λ.φ_range, Matrix.mul_assoc (legMs (q := q) sort pc ⊗ₖ _),
      balanceWith_hetero_right sort _ _ _ _ (fun η => (hbA η).1), ← Matrix.mul_assoc, kron_one_comm,
      Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ), ← Y'.Λ.φ_range, Matrix.mul_assoc, lift_phi_partial hpc Y']
  · symm
    conv_lhs => rw [← hQψ', ← Matrix.mul_assoc, ← kron_one_comm, ← Y.Λ.ψ_range, Matrix.mul_assoc Y.Λ.ψ Y.Λ.ψᴴ,
      ← hc2A, ← Matrix.mul_assoc, Matrix.mul_assoc (Y.Λ.ψ * _), Y'.Λ.ψ_source, Matrix.mul_assoc Y.Λ.ψ,
      ← Matrix.mul_assoc (flᴴ ⊗ₖ _),
      ← balanceWith_hetero_left sort _ _ _ _ (fun η => (hbA η).2), Matrix.mul_assoc (balanceWith _ _ _),
      kron_one_comm, ← Matrix.mul_assoc (balanceWith _ _ _), ← Y.Λ.ψ_source, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, lift_psi_partial hpc Y]

/-- The passage through a string, read on `M ⊗ U ⊗ H`, is natural in the object when the passage through the padded
string is. -/
theorem liftStringPass_nat (f : Matrix Xo' Xo ℂ) (T : List Bool)
    (hT : cX' T * (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) * cX T) :
    liftStringPass (M := M) (sort := sort) cX' T *
        (f ⊗ₖ (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ)) =
      ((1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ f) *
        liftStringPass (M := M) (sort := sort) cX T := by
  unfold liftStringPass
  simp only [Matrix.mul_assoc]
  rw [← kron_one_comm, ← Matrix.mul_assoc (cX' T), hT, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)),
    kron_one_comm, Matrix.mul_assoc]

theorem stringSandwich_nat (f : Matrix Xo' Xo ℂ) (T : List Bool)
    (Dm : Matrix ((((Gm × (G × strType q T)) × Gh)) × Xo) (Xo × ((Gm × (G × strType q T)) × Gh)) ℂ)
    (Dm' : Matrix ((((Gm × (G × strType q T)) × Gh)) × Xo') (Xo' × ((Gm × (G × strType q T)) × Gh)) ℂ)
    (hD : Dm' * (f ⊗ₖ (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ)) =
      ((1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ f) * Dm) :
    stringSandwich (M := M) (pc := pc) Dm' *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))) *
        stringSandwich (M := M) (pc := pc) Dm := by
  have hpt := nat_apply hD
  ext ⟨u', h₁, x', m₁⟩ ⟨⟨h, x, m⟩, u⟩
  simp only [stringSandwich, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_out (A := Xo') (B := G) (C := strType q [false]) (D := G) (E := strType q [true]),
    sum_four_out (A := Xo) (B := G) (C := strType q [false]) (D := G) (E := strType q [true])]
  refine Finset.sum_congr rfl fun (h' : G) _ => Finset.sum_congr rfl fun (t' : strType q [false]) _ =>
    Finset.sum_congr rfl fun (g'' : G) _ => Finset.sum_congr rfl fun (t'' : strType q [true]) _ => ?_
  have e := hpt ((((g'', t''), u'), h₁)) x' x ((m, u), (h', t'))
  calc ∑ ξ, star (capVec M sort pc (h, g'', t'')) * capVec M sort pc ((h', t'), m₁) *
          Dm' ((((g'', t''), u'), h₁), x') (ξ, (m, u), h', t') * f ξ x
      = star (capVec M sort pc (h, g'', t'')) * capVec M sort pc ((h', t'), m₁) *
          ∑ ξ, Dm' ((((g'', t''), u'), h₁), x') (ξ, (m, u), h', t') * f ξ x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = star (capVec M sort pc (h, g'', t'')) * capVec M sort pc ((h', t'), m₁) *
          ∑ y, f x' y * Dm ((((g'', t''), u'), h₁), y) (x, (m, u), h', t') := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The encoding of the target lift against `1 ⊗ f ⊗ 1`: `A'^* (1 ⊗ f ⊗ 1) = f^♮ A^*`, from the `φ` clause. -/
theorem liftEncoding_adj_natural {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (1 : Matrix Gm Gm ℂ) ⊗ₖ fl * Y.Λ.φ) :
    (liftEncoding Y')ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) = fl * (liftEncoding Y)ᴴ := by
  have hpt := phi_clause_apply h
  ext x' ⟨⟨g, t⟩, ξ, a₀⟩
  simp only [liftEncoding, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_sum, star_mul', star_star, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_out (A := Xo') (B := G) (C := strType q [true]),
    sum_three_out (A := Y.Λ.L) (B := G) (C := strType q [true])]
  refine Finset.sum_congr rfl fun (x₁ : G) _ => Finset.sum_congr rfl fun (x₂ : strType q [true]) _ => ?_
  have e := hpt (x₁, x₂) x' ξ a₀
  calc _ = star (capVec M sort pc ((g, t), x₁, x₂)) * ∑ x, Y'.Λ.φ ((x₁, x₂), x') (x, a₀) * f x ξ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = star (capVec M sort pc ((g, t), x₁, x₂)) * ∑ l, fl x' l * Y.Λ.φ ((x₁, x₂), l) (ξ, a₀) := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The second encoding against `1 ⊗ f ⊗ 1`: `(1 ⊗ f ⊗ 1) B = B' f^♮`, from the `ψ` clause. -/
theorem liftEncodingR_natural {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : Y'.Λ.ψ * (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncodingR Y = liftEncodingR Y' * fl := by
  have hpt := psi_clause_apply h
  ext ⟨⟨g, t⟩, x', a₀⟩ l
  simp only [liftEncodingR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_out (A := Xo) (B := G) (C := strType q [false]),
    sum_three_out (A := Y'.Λ.L) (B := G) (C := strType q [false])]
  refine Finset.sum_congr rfl fun (x₁ : G) _ => Finset.sum_congr rfl fun (x₂ : strType q [false]) _ => ?_
  have e := hpt (g, t) x' l (x₁, x₂)
  calc _ = capVec M sort pc ((x₁, x₂), a₀) * ∑ x, f x' x * Y.Λ.ψ ((g, t), x) (l, x₁, x₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = capVec M sort pc ((x₁, x₂), a₀) * ∑ x, Y'.Λ.ψ ((g, t), x') (x, x₁, x₂) * fl x l := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The passage through the host, read on `M ⊗ H`, is natural in the object when the passage through the host
is. -/
theorem liftHostPass_nat (f : Matrix Xo' Xo ℂ)
    (h₀ : cX' [] * (f ⊗ₖ (1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ)) =
      ((1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ f) * cX []) :
    liftHostPass (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPass (M := M) (sort := sort) cX := by
  unfold liftHostPass
  simp only [Matrix.mul_assoc]
  rw [← kron_one_comm, ← Matrix.mul_assoc (cX' []), h₀, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)), kron_one_comm, Matrix.mul_assoc]

/-- **The lifts of maps commute with the passages through every string** (L2):
`R_{X', T} (f^♮ ⊗ 1) = (1 ⊗ f^♮) R_{X, T}`, when `f` commutes with the passages through `T⁺`. -/
theorem isLiftOf_passage (hpc : IsPlace M sort pc) {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) (T : List Bool)
    (hT : cX' T * (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) * cX T) :
    Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T := by
  obtain ⟨hP, hQ, -, -, hgram⟩ := isPlace_legs hpc
  have hS := stringSandwich_nat (pc := pc) f T _ _ (liftStringPass_nat f T hT)
  rw [stringSandwich_liftStringPass Y' hP T, stringSandwich_liftStringPass Y hP T] at hS
  have hA := liftEncoding_adj_natural h.2.1
  have hB := liftEncodingR_natural h.2.2
  have k1 : (liftEncoding Y')ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) *
      (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) *
        ((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hA, Matrix.mul_kronecker_mul]
  have k2 : (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y) =
      (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y' *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) := by
    rw [← Matrix.mul_kronecker_mul, hB, Matrix.mul_kronecker_mul]
  refine cancel_encodings (liftEncoding Y) (liftEncodingR Y') (legSize M) (shore_size_ne_zero M)
    (liftEncoding_gram Y _ hgram hP) (liftEncodingR_gram Y' _ hgram hQ) ?_
  simp only [Matrix.mul_assoc] at hS ⊢
  rw [k1, ← Matrix.mul_assoc ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))), k2] at hS
  simp only [Matrix.mul_assoc] at hS
  exact hS

end Shores

end SymPlGH.Paper.Section15Steps
