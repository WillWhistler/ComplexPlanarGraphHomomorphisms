module

public import SymPlGH.Evaluation.Odd.Fine.PinLetterBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letterwise bend of the total-zero projection when the atoms pass the twist literally (Lemma 15.17)

See Lemmas 15.17 and 15.16.

Two strands `R`, `L` with the twist `E : L ⊗ R → R ⊗ L` make the host `R ⊗ L`; the middle exchange `W` of two host
letters is `1 ⊗ E ⊗ 1`. With atoms `A_x` on `R` and `C_y` on `L` whose transposes are atoms again, the total-zero
projection of two host letters is `Φ = Wᴴ (Σ_x A_xᵀ ⊗ A_x ⊗ Σ_y C_yᵀ ⊗ C_y) W` and the host cup is `n = Wᴴ (δ_R ⊗ δ_L)`.
When the atoms pass `E` literally:

* `twistMid_kron`: `W (Mᵀ ⊗ M) = ((Aᵀ ⊗ A) ⊗ (Cᵀ ⊗ C)) W` for `M = A ⊗ C`, so `Φ = Σ M_(xy)ᵀ ⊗ M_(xy)`;
* `hostCup_pair`: `(M ⊗ 1) n = (1 ⊗ Mᵀ) n`, hence `M ĉ = ĉ M` for `ĉ = cupMat n`;
* **`totalZero_letterBend`**: `(ĉ ⊗ ĉ) Φᵀ = Φ (ĉ ⊗ ĉ)`, the letterwise law.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {Rr Ll : Type} [Fintype Rr] [DecidableEq Rr] [Fintype Ll] [DecidableEq Ll]

/-- The regrouping `((r₁, r₂), (l₁, l₂)) ↦ (r₁, ((r₂, l₁), l₂))`. -/
def twistRegroupR : (Rr × Rr) × (Ll × Ll) ≃ Rr × ((Rr × Ll) × Ll) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regrouping `((r₁, l₁), (r₂, l₂)) ↦ (r₁, ((l₁, r₂), l₂))`. -/
def twistRegroupH : (Rr × Ll) × (Rr × Ll) ≃ Rr × ((Ll × Rr) × Ll) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The middle exchange of two host letters** `(R L)(R L) → (R R)(L L)`: the twist `E` on the middle pair. -/
def twistMid (E : Matrix (Rr × Ll) (Ll × Rr) ℂ) : Matrix ((Rr × Rr) × (Ll × Ll)) ((Rr × Ll) × (Rr × Ll)) ℂ :=
  ((1 : Matrix Rr Rr ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix Ll Ll ℂ))).submatrix twistRegroupR twistRegroupH

theorem kron4_regroupR (A₁ : Matrix Rr Rr ℂ) (A₂ : Matrix Rr Rr ℂ) (C₁ : Matrix Ll Ll ℂ)
    (C₂ : Matrix Ll Ll ℂ) :
    (A₁ ⊗ₖ ((A₂ ⊗ₖ C₁) ⊗ₖ C₂)).submatrix twistRegroupR twistRegroupR =
      (A₁ ⊗ₖ A₂) ⊗ₖ (C₁ ⊗ₖ C₂) := by
  ext ⟨⟨r, r'⟩, ⟨l, l'⟩⟩ ⟨⟨s, s'⟩, ⟨k, k'⟩⟩
  simp only [twistRegroupR, Equiv.coe_fn_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  ring

theorem kron4_regroupH (A₁ : Matrix Rr Rr ℂ) (C₁ : Matrix Ll Ll ℂ) (A₂ : Matrix Rr Rr ℂ) (C₂ : Matrix Ll Ll ℂ) :
    (A₁ ⊗ₖ ((C₁ ⊗ₖ A₂) ⊗ₖ C₂)).submatrix twistRegroupH twistRegroupH =
      (A₁ ⊗ₖ C₁) ⊗ₖ (A₂ ⊗ₖ C₂) := by
  ext ⟨⟨r, l⟩, ⟨r', l'⟩⟩ ⟨⟨s, k⟩, ⟨s', k'⟩⟩
  simp only [twistRegroupH, Equiv.coe_fn_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  ring

/-- **The middle exchange intertwines a tensor of letter maps passing the twist literally**: from
`E (C₁ ⊗ A₂) = (A₂ ⊗ C₁) E`, `W ((A₁ ⊗ C₁) ⊗ (A₂ ⊗ C₂)) = ((A₁ ⊗ A₂) ⊗ (C₁ ⊗ C₂)) W`. -/
theorem twistMid_kron (E : Matrix (Rr × Ll) (Ll × Rr) ℂ) (A₁ A₂ : Matrix Rr Rr ℂ) (C₁ C₂ : Matrix Ll Ll ℂ)
    (h : E * (C₁ ⊗ₖ A₂) = (A₂ ⊗ₖ C₁) * E) :
    twistMid E * ((A₁ ⊗ₖ C₁) ⊗ₖ (A₂ ⊗ₖ C₂)) = ((A₁ ⊗ₖ A₂) ⊗ₖ (C₁ ⊗ₖ C₂)) * twistMid E := by
  rw [← kron4_regroupH, ← kron4_regroupR, twistMid, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The middle exchange of a unitary twist is unitary. -/
theorem twistMid_unitary (E : Matrix (Rr × Ll) (Ll × Rr) ℂ) (h₁ : Eᴴ * E = 1) (h₂ : E * Eᴴ = 1) :
    (twistMid E)ᴴ * twistMid E = 1 ∧ twistMid E * (twistMid E)ᴴ = 1 := by
  unfold twistMid
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  constructor
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₂, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The pair of identity cups on `(R R)(L L)`. -/
def cupRL : Matrix ((Rr × Rr) × (Ll × Ll)) Unit ℂ :=
  Matrix.of fun p _ => (if p.1.1 = p.1.2 then (1 : ℂ) else 0) * (if p.2.1 = p.2.2 then (1 : ℂ) else 0)

/-- The identity cups move letter maps across as transposes. -/
theorem cupRL_transpose (A : Matrix Rr Rr ℂ) (C : Matrix Ll Ll ℂ) :
    ((A ⊗ₖ (1 : Matrix Rr Rr ℂ)) ⊗ₖ (C ⊗ₖ (1 : Matrix Ll Ll ℂ))) * (cupRL : Matrix ((Rr × Rr) × (Ll × Ll)) Unit ℂ) =
      (((1 : Matrix Rr Rr ℂ) ⊗ₖ Aᵀ) ⊗ₖ ((1 : Matrix Ll Ll ℂ) ⊗ₖ Cᵀ)) * cupRL (Rr := Rr) (Ll := Ll) := by
  ext ⟨⟨r, r'⟩, ⟨l, l'⟩⟩ u
  simp [Matrix.mul_apply, cupRL, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]

/-- **The host cup passes letter maps literally passing the twist as transposes**:
`(M ⊗ 1) n = (1 ⊗ Mᵀ) n` for `M = A ⊗ C` and `n = Wᴴ (δ_R ⊗ δ_L)`. -/
theorem hostCup_pair (E : Matrix (Rr × Ll) (Ll × Rr) ℂ) (h₁ : Eᴴ * E = 1) (h₂ : E * Eᴴ = 1)
    (A : Matrix Rr Rr ℂ) (C : Matrix Ll Ll ℂ)
    (hR : E * ((1 : Matrix Ll Ll ℂ) ⊗ₖ Aᵀ) = (Aᵀ ⊗ₖ (1 : Matrix Ll Ll ℂ)) * E)
    (hL : E * (C ⊗ₖ (1 : Matrix Rr Rr ℂ)) = ((1 : Matrix Rr Rr ℂ) ⊗ₖ C) * E) :
    ((A ⊗ₖ C) ⊗ₖ (1 : Matrix (Rr × Ll) (Rr × Ll) ℂ)) * ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll)) =
      ((1 : Matrix (Rr × Ll) (Rr × Ll) ℂ) ⊗ₖ (A ⊗ₖ C)ᵀ) * ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll)) := by
  obtain ⟨hW₁, hW₂⟩ := twistMid_unitary E h₁ h₂
  have one : (1 : Matrix (Rr × Ll) (Rr × Ll) ℂ) = (1 : Matrix Rr Rr ℂ) ⊗ₖ (1 : Matrix Ll Ll ℂ) :=
    Matrix.one_kronecker_one.symm
  have k1 := twistMid_kron E A (1 : Matrix Rr Rr ℂ) C (1 : Matrix Ll Ll ℂ) hL
  have k2 := twistMid_kron E (1 : Matrix Rr Rr ℂ) Aᵀ (1 : Matrix Ll Ll ℂ) Cᵀ hR
  -- move the twist across
  have m1 : ((A ⊗ₖ C) ⊗ₖ (1 : Matrix (Rr × Ll) (Rr × Ll) ℂ)) * (twistMid E)ᴴ =
      (twistMid E)ᴴ * ((A ⊗ₖ (1 : Matrix Rr Rr ℂ)) ⊗ₖ (C ⊗ₖ (1 : Matrix Ll Ll ℂ))) := by
    rw [one]
    calc _ = (twistMid E)ᴴ * (twistMid E * ((A ⊗ₖ C) ⊗ₖ ((1 : Matrix Rr Rr ℂ) ⊗ₖ (1 : Matrix Ll Ll ℂ)))) *
          (twistMid E)ᴴ := by rw [← Matrix.mul_assoc, hW₁, Matrix.one_mul]
      _ = _ := by rw [k1, Matrix.mul_assoc, Matrix.mul_assoc, hW₂, Matrix.mul_one]
  have m2 : ((1 : Matrix (Rr × Ll) (Rr × Ll) ℂ) ⊗ₖ (A ⊗ₖ C)ᵀ) * (twistMid E)ᴴ =
      (twistMid E)ᴴ * (((1 : Matrix Rr Rr ℂ) ⊗ₖ Aᵀ) ⊗ₖ ((1 : Matrix Ll Ll ℂ) ⊗ₖ Cᵀ)) := by
    rw [one, ← Matrix.kroneckerMap_transpose]
    calc _ = (twistMid E)ᴴ * (twistMid E * (((1 : Matrix Rr Rr ℂ) ⊗ₖ (1 : Matrix Ll Ll ℂ)) ⊗ₖ (Aᵀ ⊗ₖ Cᵀ))) *
          (twistMid E)ᴴ := by rw [← Matrix.mul_assoc, hW₁, Matrix.one_mul]
      _ = _ := by rw [k2, Matrix.mul_assoc, Matrix.mul_assoc, hW₂, Matrix.mul_one]
  calc ((A ⊗ₖ C) ⊗ₖ (1 : Matrix (Rr × Ll) (Rr × Ll) ℂ)) * ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll))
      = (twistMid E)ᴴ * (((A ⊗ₖ (1 : Matrix Rr Rr ℂ)) ⊗ₖ (C ⊗ₖ (1 : Matrix Ll Ll ℂ))) *
          cupRL (Rr := Rr) (Ll := Ll)) := by
        rw [← Matrix.mul_assoc, m1, Matrix.mul_assoc]
    _ = (twistMid E)ᴴ * ((((1 : Matrix Rr Rr ℂ) ⊗ₖ Aᵀ) ⊗ₖ ((1 : Matrix Ll Ll ℂ) ⊗ₖ Cᵀ)) *
          cupRL (Rr := Rr) (Ll := Ll)) := by
        rw [cupRL_transpose]
    _ = _ := by rw [← Matrix.mul_assoc, ← m2, Matrix.mul_assoc]

private theorem kron_sum_right' {ι a b c d : Type} [Fintype ι] (A : Matrix a b ℂ) (f : ι → Matrix c d ℂ) :
    A ⊗ₖ (∑ i, f i) = ∑ i, A ⊗ₖ f i := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem transpose_sum' {ι a b : Type} [Fintype ι] (f : ι → Matrix a b ℂ) : (∑ i, f i)ᵀ = ∑ i, (f i)ᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.sum_apply]

/-- **The letterwise bend of the total-zero projection** (Lemma 15.17): when the atoms `A_x` of `R` and `C_y` of
`L` pass the twist `E` literally and their transposes are atoms, `(ĉ ⊗ ĉ) Φᵀ = Φ (ĉ ⊗ ĉ)` for the total-zero
projection `Φ = Wᴴ (Σ_x A_xᵀ ⊗ A_x ⊗ Σ_y C_yᵀ ⊗ C_y) W` and the host cup `ĉ = cupMat (Wᴴ (δ_R ⊗ δ_L))`. -/
theorem totalZero_letterBend (E : Matrix (Rr × Ll) (Ll × Rr) ℂ) (h₁ : Eᴴ * E = 1) (h₂ : E * Eᴴ = 1)
    {ιR ιL : Type} [Fintype ιR] [Fintype ιL] (A : ιR → Matrix Rr Rr ℂ) (C : ιL → Matrix Ll Ll ℂ)
    (σR : ιR ≃ ιR) (σL : ιL ≃ ιL) (hA : ∀ x, (A x)ᵀ = A (σR x)) (hC : ∀ y, (C y)ᵀ = C (σL y))
    (hR : ∀ x, E * ((1 : Matrix Ll Ll ℂ) ⊗ₖ A x) = (A x ⊗ₖ (1 : Matrix Ll Ll ℂ)) * E)
    (hL : ∀ y, E * (C y ⊗ₖ (1 : Matrix Rr Rr ℂ)) = ((1 : Matrix Rr Rr ℂ) ⊗ₖ C y) * E) :
    (cupMat ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll)) ⊗ₖ
        cupMat ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll))) *
      ((twistMid E)ᴴ * ((∑ x, (A x)ᵀ ⊗ₖ A x) ⊗ₖ (∑ y, (C y)ᵀ ⊗ₖ C y)) * twistMid E)ᵀ =
      ((twistMid E)ᴴ * ((∑ x, (A x)ᵀ ⊗ₖ A x) ⊗ₖ (∑ y, (C y)ᵀ ⊗ₖ C y)) * twistMid E) *
        (cupMat ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll)) ⊗ₖ
          cupMat ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll))) := by
  obtain ⟨hW₁, hW₂⟩ := twistMid_unitary E h₁ h₂
  set c := cupMat ((twistMid E)ᴴ * cupRL (Rr := Rr) (Ll := Ll)) with hc_def
  -- the passing of mixed products
  have hmix : ∀ x y, E * ((C y)ᵀ ⊗ₖ A x) = (A x ⊗ₖ (C y)ᵀ) * E := by
    intro x y
    have e1 : (C y)ᵀ ⊗ₖ A x = ((C y)ᵀ ⊗ₖ (1 : Matrix Rr Rr ℂ)) * ((1 : Matrix Ll Ll ℂ) ⊗ₖ A x) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have e2 : A x ⊗ₖ (C y)ᵀ = ((1 : Matrix Rr Rr ℂ) ⊗ₖ (C y)ᵀ) * (A x ⊗ₖ (1 : Matrix Ll Ll ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e1, e2, ← Matrix.mul_assoc, hC, hL, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, ← hC]
  -- the total-zero projection as a sum of products
  have hΦ : (twistMid E)ᴴ * ((∑ x, (A x)ᵀ ⊗ₖ A x) ⊗ₖ (∑ y, (C y)ᵀ ⊗ₖ C y)) * twistMid E =
      ∑ x, ∑ y, (A x ⊗ₖ C y)ᵀ ⊗ₖ (A x ⊗ₖ C y) := by
    rw [sum_kron_left, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [kron_sum_right', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have k := twistMid_kron E (A x)ᵀ (A x) (C y)ᵀ (C y) (hmix x y)
    rw [Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, hW₁, Matrix.one_mul, ← Matrix.kroneckerMap_transpose]
  -- each product commutes with the cut cup
  have hcomm : ∀ x y, (A x ⊗ₖ C y) * c = c * (A x ⊗ₖ C y) := by
    intro x y
    have hR' : E * ((1 : Matrix Ll Ll ℂ) ⊗ₖ (A x)ᵀ) = ((A x)ᵀ ⊗ₖ (1 : Matrix Ll Ll ℂ)) * E := by
      rw [hA]; exact hR (σR x)
    have hp := hostCup_pair E h₁ h₂ (A x) (C y) hR' (hL y)
    have k := cupMat_pair_comm (A x ⊗ₖ C y) (A x ⊗ₖ C y)ᵀ _ hp
    rw [Matrix.transpose_transpose] at k
    exact k
  have hcommT : ∀ x y, (A x ⊗ₖ C y)ᵀ * c = c * (A x ⊗ₖ C y)ᵀ := by
    intro x y
    rw [← Matrix.kroneckerMap_transpose, hA, hC]
    exact hcomm (σR x) (σL y)
  have hswap : ∑ x, ∑ y, (A x ⊗ₖ C y) ⊗ₖ (A x ⊗ₖ C y)ᵀ = ∑ x, ∑ y, (A x ⊗ₖ C y)ᵀ ⊗ₖ (A x ⊗ₖ C y) := by
    rw [← Equiv.sum_comp σR]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp σL]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : A (σR x) ⊗ₖ C (σL y) = (A x ⊗ₖ C y)ᵀ := by rw [← hA, ← hC, Matrix.kroneckerMap_transpose]
    rw [e, Matrix.transpose_transpose]
  have hT : (∑ x, ∑ y, (A x ⊗ₖ C y)ᵀ ⊗ₖ (A x ⊗ₖ C y))ᵀ = ∑ x, ∑ y, (A x ⊗ₖ C y) ⊗ₖ (A x ⊗ₖ C y)ᵀ := by
    rw [transpose_sum']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [transpose_sum']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose]
  rw [hΦ, hT, ← hswap, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcomm, hcommT]

end SymPlGH.Evaluation.Odd.Fine
