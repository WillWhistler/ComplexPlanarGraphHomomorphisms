module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Combinatorics.Colex

/-!
# Steps 3 and 4 of Lemma 46.7, for an abstract family of Clifford generators

`γ : κ → Matrix ι ι ℂ` satisfies the Clifford relations `γ_k γ_m + γ_m γ_k = 2 δ_{km}`
(`IsClifford`), and `γ(v) = Σ_k v_k γ_k` (`cliffordSum`), so that
`γ(v) γ(w) + γ(w) γ(v) = 2 (v, w)` for the bilinear form `(v, w) = Σ_k v_k w_k`.

* Step 3 (`orth_of_tensor`): if `A` is invertible and `Σ_k Aγ_kA⁻¹ ⊗ Aγ_kA⁻¹ = Σ_k γ_k ⊗ γ_k`,
  then `A γ(v) A⁻¹ = γ(Qv)` with `Qᵀ Q = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Clifford

open Matrix Finset Polynomial
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Clifford relations `γ_k γ_m + γ_m γ_k = 2 δ_{km}`. -/
def IsClifford (γ : κ → Matrix ι ι ℂ) : Prop :=
  ∀ k m, γ k * γ m + γ m * γ k = if k = m then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0

/-- `γ(v) = Σ_k v_k γ_k`. -/
def cliffordSum (γ : κ → Matrix ι ι ℂ) (v : κ → ℂ) : Matrix ι ι ℂ := ∑ k, v k • γ k

variable {γ : κ → Matrix ι ι ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem cliffordSum_mul_expand (v w : κ → ℂ) :
    cliffordSum γ v * cliffordSum γ w = ∑ k, ∑ m, (v k * w m) • (γ k * γ m) := by
  simp only [cliffordSum, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]

theorem cliffordSum_anticomm (hγ : IsClifford γ) (v w : κ → ℂ) :
    cliffordSum γ v * cliffordSum γ w + cliffordSum γ w * cliffordSum γ v = (2 * (v ⬝ᵥ w)) • (1 : Matrix ι ι ℂ) := by
  have h2 : cliffordSum γ w * cliffordSum γ v = ∑ k, ∑ m, (v k * w m) • (γ m * γ k) := by
    rw [cliffordSum_mul_expand, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  rw [cliffordSum_mul_expand, h2, ← Finset.sum_add_distrib]
  have hγ' : ∀ k m, γ k * γ m + γ m * γ k = _ := hγ
  simp only [← Finset.sum_add_distrib, ← smul_add, hγ', smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [dotProduct, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  ring

theorem cliffordSum_sq (hγ : IsClifford γ) (v : κ → ℂ) :
    cliffordSum γ v * cliffordSum γ v = (v ⬝ᵥ v) • (1 : Matrix ι ι ℂ) := by
  have h := cliffordSum_anticomm hγ v v
  rw [← two_smul ℂ (cliffordSum γ v * cliffordSum γ v), mul_smul] at h
  exact smul_right_injective _ two_ne_zero h

theorem trace_cliffordSum_mul (hγ : IsClifford γ) (v w : κ → ℂ) :
    trace (cliffordSum γ v * cliffordSum γ w) = Fintype.card ι * (v ⬝ᵥ w) := by
  have h := congrArg trace (cliffordSum_anticomm hγ v w)
  rw [trace_add, trace_mul_comm (cliffordSum γ w), trace_smul, trace_one, smul_eq_mul] at h
  linear_combination h / 2

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem cliffordSum_smul (c : ℂ) (v : κ → ℂ) : cliffordSum γ (c • v) = c • cliffordSum γ v := by
  simp [cliffordSum, Finset.smul_sum, smul_smul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem cliffordSum_add (v w : κ → ℂ) : cliffordSum γ (v + w) = cliffordSum γ v + cliffordSum γ w := by
  simp [cliffordSum, add_smul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem cliffordSum_single (k : κ) : cliffordSum γ (Pi.single k 1) = γ k := by
  simp [cliffordSum, Pi.single_apply]

theorem trace_mul_gamma (hγ : IsClifford γ) (k m : κ) :
    trace (γ k * γ m) = if k = m then (Fintype.card ι : ℂ) else 0 := by
  rw [← cliffordSum_single (γ := γ) k, ← cliffordSum_single (γ := γ) m, trace_cliffordSum_mul hγ]
  by_cases h : k = m
  · subst h; simp
  · simp [h, Ne.symm h, Pi.single_apply, dotProduct]

/-! ## The partial trace -/

/-- The partial trace of `M` against `Y` on the second factor. -/
def ptr (M : Matrix (ι × ι) (ι × ι) ℂ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ a, ∑ b, M (i, a) (j, b) * Y b a

omit [DecidableEq ι] in
theorem ptr_kron (X Z Y : Matrix ι ι ℂ) : ptr (X ⊗ₖ Z) Y = trace (Z * Y) • X := by
  ext i j
  simp only [ptr, of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem ptr_sum (f : κ → Matrix (ι × ι) (ι × ι) ℂ) (Y : Matrix ι ι ℂ) :
    ptr (∑ k, f k) Y = ∑ k, ptr (f k) Y := by
  ext i j
  simp only [ptr, of_apply, Matrix.sum_apply, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-! ## Step 3 -/

/-- **Step 3.** An invertible `A` with `Σ_k Aγ_kA⁻¹ ⊗ Aγ_kA⁻¹ = Σ_k γ_k ⊗ γ_k` acts on the
`γ(v)` by a complex orthogonal `Q`: `A γ(v) A⁻¹ = γ(Qv)`, `Qᵀ Q = 1`. -/
theorem orth_of_tensor [Nonempty ι] (hγ : IsClifford γ) (A B : Matrix ι ι ℂ)
    (hBA : B * A = 1)
    (h : ∑ k, (A * γ k * B) ⊗ₖ (A * γ k * B) = ∑ k, γ k ⊗ₖ γ k) :
    ∃ Q : Matrix κ κ ℂ, Qᵀ * Q = 1 ∧ ∀ v, A * cliffordSum γ v * B = cliffordSum γ (Q *ᵥ v) := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hθtr : ∀ X Y : Matrix ι ι ℂ, trace (A * X * B * (A * Y * B)) = trace (X * Y) := by
    intro X Y
    have : A * X * B * (A * Y * B) = A * (X * Y) * B := by
      rw [show A * X * B * (A * Y * B) = A * X * (B * A) * Y * B by noncomm_ring, hBA]
      noncomm_ring
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  have hθ : ∀ m, (Fintype.card ι : ℂ) • (A * γ m * B) =
      ∑ k, trace (γ k * (A * γ m * B)) • γ k := by
    intro m
    have h2 := congrArg (fun M => ptr M (A * γ m * B)) h
    simp only [ptr_sum, ptr_kron] at h2
    rw [← h2]
    simp_rw [hθtr, trace_mul_gamma hγ, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  let Q : Matrix κ κ ℂ := Matrix.of fun k m => trace (γ k * (A * γ m * B)) / Fintype.card ι
  have hθQ : ∀ m, A * γ m * B = cliffordSum γ (fun k => Q k m) := by
    intro m
    apply smul_right_injective _ hcard
    simp only [hθ m, cliffordSum, Finset.smul_sum, smul_smul, Q, of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    field_simp
  refine ⟨Q, ?_, ?_⟩
  · ext m n
    have h1 := hθtr (γ m) (γ n)
    rw [hθQ m, hθQ n, trace_cliffordSum_mul hγ, trace_mul_gamma hγ] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    split_ifs at h1 ⊢ with hmn
    · simpa [dotProduct, hcard] using h1
    · simpa [dotProduct, hcard] using h1
  · intro v
    have : A * cliffordSum γ v * B = ∑ m, v m • (A * γ m * B) := by
      simp only [cliffordSum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [this]
    simp_rw [hθQ, cliffordSum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, mul_comm]

/-- The entries of `Q`: from `A γ(v) = γ(Qv) A` and `A B = 1`,
`Q_{km} = tr(γ_k A γ_m B) / dim`. -/
theorem entry_of_intertwine [Nonempty ι] (hγ : IsClifford γ) (A B : Matrix ι ι ℂ)
    (hAB : A * B = 1) (Q : Matrix κ κ ℂ) (hAQ : ∀ v, A * cliffordSum γ v = cliffordSum γ (Q *ᵥ v) * A)
    (k m : κ) :
    Q k m = (Fintype.card ι : ℂ)⁻¹ * trace (γ k * A * γ m * B) := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : γ k * A * γ m * B = cliffordSum γ (Pi.single k 1) * cliffordSum γ (Q *ᵥ Pi.single m 1) := by
    calc γ k * A * γ m * B = γ k * (A * cliffordSum γ (Pi.single m 1)) * B := by
          rw [cliffordSum_single]; noncomm_ring
      _ = γ k * cliffordSum γ (Q *ᵥ Pi.single m 1) * (A * B) := by rw [hAQ]; noncomm_ring
      _ = _ := by rw [hAB, Matrix.mul_one, cliffordSum_single]
  rw [h1, trace_cliffordSum_mul hγ, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  simp [mulVec, dotProduct, Pi.single_apply]

end SymPlGH.Paper.MatchgateCycles.Clifford
