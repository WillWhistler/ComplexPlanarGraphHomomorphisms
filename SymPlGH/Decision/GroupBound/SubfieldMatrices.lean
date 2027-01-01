module

public import SymPlGH.Decision.Arithmetic.CycField
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Complex matrices with entries in a subfield, up to scale (Lemma 42.3 and Section 43)

Lemma 42.3 (representatives over one number field) and Section 43 (field representatives up to scale of
the single `A_u` and of the insertion `I=ξ_X h` into `X h L_g` are required, over one number field of degree `b`).

For a subfield `T` of `ℂ`:

* `InField T M`: **the entries of `M` lie in `T`**; closed under sums, differences, products, Kronecker products,
  reindexing, scalars of `T`, and adjoints when `T` is closed under conjugation (`StarClosed`);
* `ScaledIn T M`: **`M` is a complex multiple of a matrix with entries in `T`**; closed under products, Kronecker
  products, reindexing, complex scalars and (for `StarClosed T`) adjoints;
* `ScaledIn.inField_of_idem`: **an idempotent multiple of a matrix over `T` is over `T`** (the scale is fixed by a
  nonzero entry of the square);
* `scaledIn_iff_map`, `inField_iff_map`: the same as images of matrices over `T` under `algebraMap T ℂ`, the form of the
  finite group bound;
* `ScaledIn.exists_col`: a nonzero product `E A Aᴴ Eᴴ` that is a multiple of a matrix over `T` has a column
  `E A c ≠ 0` that is a multiple of a vector over `T`;
* `cycField_starClosed`: `ℚ(ζ_N)` is closed under conjugation (`ζ̄ = ζ⁻¹`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.GroupBound

open Matrix
open scoped Matrix Kronecker ComplexOrder

variable (T : IntermediateField ℚ ℂ)

/-- **The entries of a complex matrix lie in a subfield.** -/
def InField {m n : Type*} (M : Matrix m n ℂ) : Prop := ∀ i j, M i j ∈ T

/-- **A complex matrix is a multiple of a matrix with entries in a subfield.** -/
def ScaledIn {m n : Type*} (M : Matrix m n ℂ) : Prop := ∃ (c : ℂ) (W : Matrix m n ℂ), InField T W ∧ M = c • W

/-- **A subfield closed under conjugation.** -/
def StarClosed : Prop := ∀ z ∈ T, star z ∈ T

variable {T}
variable {l m n o p : Type*}

namespace InField

/-- The zero matrix has entries in `T`. -/
theorem zero : InField T (0 : Matrix m n ℂ) := fun _ _ => T.zero_mem

/-- The identity matrix has entries in `T`. -/
theorem one [DecidableEq n] : InField T (1 : Matrix n n ℂ) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  · exact T.one_mem
  · exact T.zero_mem

/-- Matrices with entries in `T` are closed under sums. -/
theorem add {M N : Matrix m n ℂ} (hM : InField T M) (hN : InField T N) : InField T (M + N) :=
  fun i j => T.add_mem (hM i j) (hN i j)

/-- Matrices with entries in `T` are closed under differences. -/
theorem sub {M N : Matrix m n ℂ} (hM : InField T M) (hN : InField T N) : InField T (M - N) :=
  fun i j => T.sub_mem (hM i j) (hN i j)

/-- Matrices with entries in `T` are closed under negation. -/
theorem neg {M : Matrix m n ℂ} (hM : InField T M) : InField T (-M) := fun i j => T.neg_mem (hM i j)

/-- Matrices with entries in `T` are closed under products. -/
theorem mul [Fintype n] {M : Matrix m n ℂ} {N : Matrix n o ℂ} (hM : InField T M) (hN : InField T N) :
    InField T (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact T.sum_mem fun k _ => T.mul_mem (hM i k) (hN k j)

/-- Matrices with entries in `T` are closed under multiplication by scalars in `T`. -/
theorem smul {M : Matrix m n ℂ} (hM : InField T M) {c : ℂ} (hc : c ∈ T) : InField T (c • M) :=
  fun i j => T.mul_mem hc (hM i j)

/-- Matrices with entries in `T` are closed under Kronecker products. -/
theorem kronecker {M : Matrix m n ℂ} {N : Matrix o p ℂ} (hM : InField T M) (hN : InField T N) :
    InField T (M ⊗ₖ N) := fun i j => T.mul_mem (hM i.1 j.1) (hN i.2 j.2)

/-- Submatrices of matrices with entries in `T` have entries in `T`. -/
theorem submatrix {M : Matrix m n ℂ} (hM : InField T M) (r : l → m) (c : o → n) : InField T (M.submatrix r c) :=
  fun i j => hM (r i) (c j)

/-- For a conjugation-closed `T`, matrices with entries in `T` are closed under conjugate
    transposes. -/
theorem conjTranspose (hT : StarClosed T) {M : Matrix m n ℂ} (hM : InField T M) : InField T Mᴴ :=
  fun i j => hT _ (hM j i)

/-- Matrices with entries in `T` are closed under finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {M : ι → Matrix m n ℂ} (hM : ∀ k ∈ s, InField T (M k)) :
    InField T (∑ k ∈ s, M k) := fun i j => by
  rw [Matrix.sum_apply]
  exact T.sum_mem fun k hk => hM k hk i j

/-- A diagonal matrix with diagonal entries in `T` has entries in `T`. -/
theorem diagonal [DecidableEq n] {d : n → ℂ} (hd : ∀ i, d i ∈ T) : InField T (Matrix.diagonal d) := fun i j => by
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact hd i
  · exact T.zero_mem

/-- A matrix with entries in `T` is a scalar multiple of one. -/
theorem scaled_in {M : Matrix m n ℂ} (hM : InField T M) : ScaledIn T M := ⟨1, M, hM, (one_smul ℂ M).symm⟩

/-- A product of a list of square matrices with entries in a subfield has entries in it. -/
theorem list_prod [Fintype n] [DecidableEq n] : ∀ (L : List (Matrix n n ℂ)), (∀ M ∈ L, InField T M) →
    InField T L.prod
  | [], _ => by rw [List.prod_nil]; exact one
  | M :: L, h => by
    rw [List.prod_cons]
    exact (h M (List.mem_cons_self ..)).mul (list_prod L fun N hN => h N (List.mem_cons_of_mem _ hN))

end InField

namespace ScaledIn

/-- The zero matrix is a scalar multiple of a matrix with entries in `T`. -/
theorem zero : ScaledIn T (0 : Matrix m n ℂ) := ⟨0, 0, InField.zero, by rw [zero_smul]⟩

/-- Scalar multiples of matrices with entries in `T` are closed under products. -/
theorem mul [Fintype n] {M : Matrix m n ℂ} {N : Matrix n o ℂ} (hM : ScaledIn T M) (hN : ScaledIn T N) :
    ScaledIn T (M * N) := by
  obtain ⟨c, W, hW, rfl⟩ := hM
  obtain ⟨c', W', hW', rfl⟩ := hN
  exact ⟨c * c', W * W', hW.mul hW', by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

/-- Scalar multiples of matrices with entries in `T` are closed under scalar multiplication. -/
theorem smul {M : Matrix m n ℂ} (hM : ScaledIn T M) (c : ℂ) : ScaledIn T (c • M) := by
  obtain ⟨c', W, hW, rfl⟩ := hM
  exact ⟨c * c', W, hW, by rw [smul_smul]⟩

/-- Scalar multiples of matrices with entries in `T` are closed under Kronecker products. -/
theorem kronecker {M : Matrix m n ℂ} {N : Matrix o p ℂ} (hM : ScaledIn T M) (hN : ScaledIn T N) :
    ScaledIn T (M ⊗ₖ N) := by
  obtain ⟨c, W, hW, rfl⟩ := hM
  obtain ⟨c', W', hW', rfl⟩ := hN
  exact ⟨c * c', W ⊗ₖ W', hW.kronecker hW', by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]⟩

/-- Submatrices of scalar multiples of matrices with entries in `T` are such multiples. -/
theorem submatrix {M : Matrix m n ℂ} (hM : ScaledIn T M) (r : l → m) (c : o → n) :
    ScaledIn T (M.submatrix r c) := by
  obtain ⟨c', W, hW, rfl⟩ := hM
  exact ⟨c', W.submatrix r c, hW.submatrix r c, rfl⟩

/-- For a conjugation-closed `T`, scalar multiples of matrices with entries in `T` are closed under
    conjugate transposes. -/
theorem conjTranspose (hT : StarClosed T) {M : Matrix m n ℂ} (hM : ScaledIn T M) : ScaledIn T Mᴴ := by
  obtain ⟨c, W, hW, rfl⟩ := hM
  exact ⟨star c, Wᴴ, hW.conjTranspose hT, by rw [Matrix.conjTranspose_smul]⟩

/-- **An idempotent multiple of a matrix over a subfield is over the subfield**: the scale is fixed by a nonzero entry
of the square. -/
theorem inField_of_idem [Fintype n] {M : Matrix n n ℂ} (hM : ScaledIn T M) (hidem : M * M = M) : InField T M := by
  by_cases h0 : M = 0
  · rw [h0]; exact InField.zero
  obtain ⟨c, W, hW, rfl⟩ := hM
  have hc : c ≠ 0 := fun h => h0 (by rw [h, zero_smul])
  obtain ⟨i, j, hij⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by ext i j; rw [Matrix.smul_apply, h i j, smul_zero, Matrix.zero_apply])
  -- `c² W² = c W`, so `c (W²)ᵢⱼ = Wᵢⱼ`
  have e : c • (W * W) = W := by
    have h := hidem
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
    have h' : c • (c • (W * W)) = c • W := by rw [smul_smul]; exact h
    exact smul_right_injective _ hc h'
  have eij := congrFun (congrFun e i) j
  rw [Matrix.smul_apply, smul_eq_mul] at eij
  have hWW : (W * W) i j ≠ 0 := fun h => hij (by rw [← eij, h, mul_zero])
  have hcT : c ∈ T := by
    have : c = W i j / (W * W) i j := by rw [← eij, mul_div_assoc, div_self hWW, mul_one]
    rw [this]
    exact T.div_mem (hW i j) (hW.mul hW i j)
  exact hW.smul hcT

/-- **A nonzero product `E A Aᴴ Eᴴ` that is a multiple of a matrix over a subfield has a column `E A c` that is a
nonzero multiple of a vector over the subfield.** -/
theorem exists_col [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] {E : Matrix m n ℂ} {A : Matrix n o ℂ}
    (hM : ScaledIn T (E * A * Aᴴ * Eᴴ)) (h0 : E * A ≠ 0) :
    ∃ c : Matrix o Unit ℂ, E * (A * c) ≠ 0 ∧ ScaledIn T (E * (A * c)) := by
  have hne : E * A * Aᴴ * Eᴴ ≠ 0 := by
    intro h
    apply h0
    have h' : (E * A) * (E * A)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
      exact h
    exact Matrix.self_mul_conjTranspose_eq_zero.mp h'
  obtain ⟨i, j, hij⟩ : ∃ i j, (E * A * Aᴴ * Eᴴ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  let s : Matrix m Unit ℂ := Matrix.of fun k _ => if k = j then 1 else 0
  have hcol : ∀ i', (E * A * Aᴴ * Eᴴ * s) i' () = (E * A * Aᴴ * Eᴴ) i' j := by
    intro i'
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [s]
    · intro k _ hk
      simp [s, hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hEq : E * (A * (Aᴴ * Eᴴ * s)) = E * A * Aᴴ * Eᴴ * s := by simp only [Matrix.mul_assoc]
  refine ⟨Aᴴ * Eᴴ * s, ?_, ?_⟩
  · rw [hEq]
    intro h
    apply hij
    rw [← hcol i, h, Matrix.zero_apply]
  · rw [hEq]
    refine hM.mul (InField.scaled_in fun k _ => ?_)
    change (if k = j then (1 : ℂ) else 0) ∈ T
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem

end ScaledIn

/-- A complex matrix with entries in a subfield is the image of a matrix over the subfield. -/
theorem inField_iff_map {M : Matrix m n ℂ} : InField T M ↔ ∃ W : Matrix m n T, M = W.map (algebraMap T ℂ) := by
  constructor
  · intro h
    exact ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl⟩
  · rintro ⟨W, rfl⟩ i j
    exact (W i j).2

/-- A multiple of a matrix with entries in a subfield is a multiple of the image of a matrix over the subfield. -/
theorem scaledIn_iff_map {M : Matrix m n ℂ} :
    ScaledIn T M ↔ ∃ (W : Matrix m n T) (c : ℂ), M = c • W.map (algebraMap T ℂ) := by
  constructor
  · rintro ⟨c, W, hW, rfl⟩
    obtain ⟨W', rfl⟩ := inField_iff_map.mp hW
    exact ⟨W', c, rfl⟩
  · rintro ⟨W, c, rfl⟩
    exact ⟨c, W.map (algebraMap T ℂ), inField_iff_map.mpr ⟨W, rfl⟩, rfl⟩

/-- **The cyclotomic field `ℚ(ζ_N)` is closed under conjugation**: the conjugate of `ζ_N` is `ζ_N⁻¹`. -/
theorem cycField_starClosed (N : ℕ) : StarClosed (SymPlGH.Decision.Arithmetic.cycField N) := by
  intro z hz
  let f : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hζ : f (SymPlGH.Decision.Arithmetic.zetaC N) = (SymPlGH.Decision.Arithmetic.zetaC N)⁻¹ := by
    change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / N)) =
      (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  have hle : (SymPlGH.Decision.Arithmetic.cycField N).map f ≤ SymPlGH.Decision.Arithmetic.cycField N := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, hζ, IntermediateField.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact IntermediateField.inv_mem _ (SymPlGH.Decision.Arithmetic.zetaC_mem N)
  exact hle ((IntermediateField.map_mem_map _ f).mpr hz)

end SymPlGH.Decision.GroupBound
