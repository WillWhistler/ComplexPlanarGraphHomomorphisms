module

public import SymPlGH.Paper.Section46MatchgateCyclesDefs

/-!
# Lemma 46.7, step 2: the entries of `Λ_l (A ⊗ A)` and `(A ⊗ A) Λ_l`

With `σ(S) = (-1)^{|S|}` and the Jordan–Wigner signs `jwSign`:

* `(Λ_l (A ⊗ A))((α, α'), (β, β')) = Σ_{j ∈ α ∆ α'} jwSign (α ∆ α') j · A(α ∆ {j}, β) A(α' ∆ {j}, β')`
  (`lambdaOp_mul_kronecker_apply`);
* `((A ⊗ A) Λ_l)((α, α'), (β, β')) = Σ_{j ∈ β ∆ β'} jwSign (β ∆ β') j · A(α, β ∆ {j}) A(α', β' ∆ {j})`
  (`kronecker_mul_lambdaOp_apply`).
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset
open scoped Kronecker symmDiff

/-- The sign `σ(S) = (-1)^{|S|}`. -/
def setSign {n : ℕ} (S : Finset (Fin n)) : ℂ := (-1) ^ S.card

/-! ## Signs -/

theorem filter_symmDiff_eq {n : ℕ} (S T : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (S ∆ T).filter p = S.filter p ∆ T.filter p := by
  ext x
  simp only [mem_filter, mem_symmDiff]
  tauto

theorem neg_one_pow_card_symmDiff {n : ℕ} (S T : Finset (Fin n)) :
    ((-1 : ℂ) ^ (S ∆ T).card) = (-1) ^ S.card * (-1) ^ T.card := by
  have h : (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
    have h1 : S ∆ T = (S \ T) ∪ (T \ S) := rfl
    rw [h1, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hS := card_sdiff_add_card_inter S T
    have hT := card_sdiff_add_card_inter T S
    rw [inter_comm T S] at hT
    omega
  rw [← pow_add, ← h, pow_add, pow_mul]
  norm_num

theorem setSign_symmDiff {n : ℕ} (S T : Finset (Fin n)) :
    setSign (S ∆ T) = setSign S * setSign T :=
  neg_one_pow_card_symmDiff S T

theorem setSign_mul_self {n : ℕ} (S : Finset (Fin n)) : setSign S * setSign S = 1 := by
  rw [setSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem setSign_symmDiff_single {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    setSign (S ∆ {j}) = -setSign S := by
  rw [setSign_symmDiff, setSign, setSign, card_singleton]
  ring

theorem jwSign_symmDiff {n : ℕ} (S T : Finset (Fin n)) (j : Fin n) :
    jwSign (S ∆ T) j = jwSign S j * jwSign T j := by
  rw [jwSign, filter_symmDiff_eq, neg_one_pow_card_symmDiff]
  rfl

theorem jwSign_singleton_self {n : ℕ} (j : Fin n) : jwSign ({j} : Finset (Fin n)) j = 1 := by
  rw [jwSign]
  have : ({j} : Finset (Fin n)).filter (· < j) = ∅ := by
    ext x
    simp only [mem_filter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact lt_irrefl _
  rw [this]
  simp

theorem jwSign_symmDiff_single {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    jwSign (S ∆ {j}) j = jwSign S j := by
  rw [jwSign_symmDiff, jwSign_singleton_self, mul_one]

theorem jwSign_mul_self {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : jwSign S j * jwSign S j = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ## The operators in symmetric-difference form -/

theorem insert_eq_symmDiff {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (h : j ∉ S) :
    insert j S = S ∆ {j} := by
  ext x
  simp only [mem_insert, mem_symmDiff, mem_singleton]
  constructor
  · rintro (rfl | hx)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨hx, fun e => h (e ▸ hx)⟩
  · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
    · exact Or.inr hx
    · exact Or.inl rfl

theorem symmDiff_single_symmDiff_single {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    S ∆ {j} ∆ {j} = S := symmDiff_symmDiff_cancel_right _ _

theorem mem_symmDiff_single_self {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    j ∈ S ∆ {j} ↔ j ∉ S := by
  simp [mem_symmDiff]

/-- `a_j(S, T) ≠ 0` only for `j ∉ S`, `T = S ∆ {j}`, with value `jwSign S j`. -/
theorem annihilation_apply_symmDiff (n : ℕ) (j : Fin n) (S T : Finset (Fin n)) :
    annihilation n j S T = if j ∉ S ∧ T = S ∆ {j} then jwSign S j else 0 := by
  rw [annihilation_apply]
  by_cases hT : j ∈ T ∧ S = T.erase j
  · obtain ⟨hjT, rfl⟩ := hT
    have hS : j ∉ T.erase j := Finset.notMem_erase j T
    have hTe : T = T.erase j ∆ {j} := by
      rw [← insert_eq_symmDiff hS, Finset.insert_erase hjT]
    rw [ite_eq_left ⟨hjT, rfl⟩, ite_eq_left ⟨hS, hTe⟩, hTe, jwSign_symmDiff_single, ← hTe]
  · rw [ite_eq_right hT, ite_eq_right]
    rintro ⟨hS, rfl⟩
    apply hT
    refine ⟨(mem_symmDiff_single_self S j).2 hS, ?_⟩
    rw [← insert_eq_symmDiff hS, Finset.erase_insert hS]

theorem creation_apply_symmDiff (n : ℕ) (j : Fin n) (S T : Finset (Fin n)) :
    creation n j S T = if j ∈ S ∧ T = S ∆ {j} then jwSign S j else 0 := by
  rw [creation, transpose_apply, annihilation_apply_symmDiff]
  by_cases h : j ∉ T ∧ S = T ∆ {j}
  · obtain ⟨hT, rfl⟩ := h
    rw [ite_eq_left ⟨hT, rfl⟩, ite_eq_left ⟨(mem_symmDiff_single_self T j).2 hT,
      (symmDiff_single_symmDiff_single T j).symm⟩, jwSign_symmDiff_single]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hS, rfl⟩
    apply h
    exact ⟨fun hj => (mem_symmDiff_single_self S j).1 hj hS,
      (symmDiff_single_symmDiff_single S j).symm⟩

/-! ## Products with a matrix -/

variable {l : ℕ}

theorem annihilation_mul_apply (j : Fin l) (M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) :
    (annihilation l j * M) S T = if j ∈ S then 0 else jwSign S j * M (S ∆ {j}) T := by
  rw [Matrix.mul_apply]
  simp_rw [annihilation_apply_symmDiff, ite_mul, zero_mul]
  by_cases h : j ∈ S
  · simp [h]
  · simp only [h, not_false_eq_true, true_and, ite_false]
    rw [Finset.sum_ite_eq' univ (S ∆ {j}) (fun U => jwSign S j * M U T)]
    simp

theorem creation_mul_apply (j : Fin l) (M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) :
    (creation l j * M) S T = if j ∈ S then jwSign S j * M (S ∆ {j}) T else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [creation_apply_symmDiff, ite_mul, zero_mul]
  by_cases h : j ∈ S
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_ite_eq' univ (S ∆ {j}) (fun U => jwSign S j * M U T)]
    simp
  · simp [h]

theorem mul_annihilation_apply (j : Fin l) (M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) :
    (M * annihilation l j) S T = if j ∈ T then jwSign T j * M S (T ∆ {j}) else 0 := by
  rw [← transpose_transpose (M * annihilation l j), transpose_apply, transpose_mul,
    ← creation, creation_mul_apply, transpose_apply]

theorem mul_creation_apply (j : Fin l) (M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) :
    (M * creation l j) S T = if j ∈ T then 0 else jwSign T j * M S (T ∆ {j}) := by
  rw [← transpose_transpose (M * creation l j), transpose_apply, transpose_mul, creation,
    transpose_transpose, annihilation_mul_apply, transpose_apply]

/-! ## The two entries -/

/-- `Σ_{j ∈ α ∆ α'} jwSign (α ∆ α') j · A(α ∆ {j}, β) A(α' ∆ {j}, β')`. -/
def rowExpr (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) (α α' β β' : Finset (Fin l)) : ℂ :=
  ∑ j ∈ α ∆ α', jwSign (α ∆ α') j * A (α ∆ {j}) β * A (α' ∆ {j}) β'

/-- `Σ_{j ∈ β ∆ β'} jwSign (β ∆ β') j · A(α, β ∆ {j}) A(α', β' ∆ {j})`. -/
def colExpr (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) (α α' β β' : Finset (Fin l)) : ℂ :=
  ∑ j ∈ β ∆ β', jwSign (β ∆ β') j * A α (β ∆ {j}) * A α' (β' ∆ {j})

theorem sum_ite_mem_symmDiff (S T : Finset (Fin l)) (g : Fin l → ℂ) :
    ∑ j, (if j ∈ S ∆ T then g j else 0) = ∑ j ∈ S ∆ T, g j := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem lambdaOp_mul_kronecker_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (α α' β β' : Finset (Fin l)) :
    (lambdaOp l * (A ⊗ₖ A)) (α, α') (β, β') = rowExpr A α α' β β' := by
  rw [lambdaOp, Finset.sum_mul, Matrix.sum_apply, rowExpr, ← sum_ite_mem_symmDiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.add_apply, kroneckerMap_apply,
    kroneckerMap_apply, annihilation_mul_apply, annihilation_mul_apply, creation_mul_apply,
    creation_mul_apply, jwSign_symmDiff]
  by_cases h1 : j ∈ α <;> by_cases h2 : j ∈ α' <;> simp [h1, h2, mem_symmDiff] <;> ring

theorem kronecker_mul_lambdaOp_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (α α' β β' : Finset (Fin l)) :
    ((A ⊗ₖ A) * lambdaOp l) (α, α') (β, β') = colExpr A α α' β β' := by
  rw [lambdaOp, Finset.mul_sum, Matrix.sum_apply, colExpr, ← sum_ite_mem_symmDiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.add_apply, kroneckerMap_apply,
    kroneckerMap_apply, mul_annihilation_apply, mul_annihilation_apply, mul_creation_apply,
    mul_creation_apply, jwSign_symmDiff]
  by_cases h1 : j ∈ β <;> by_cases h2 : j ∈ β' <;> simp [h1, h2, mem_symmDiff] <;> ring


/-! ## Parity -/

theorem parityOp_conj_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) (x y : Finset (Fin l)) :
    (parityOp l * A * parityOp l) x y = setSign x * setSign y * A x y := by
  rw [parityOp, Matrix.mul_diagonal, Matrix.diagonal_mul, setSign, setSign]
  ring

theorem hasParity_iff (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    HasParity A ↔ ∃ e : ℂ, e * e = 1 ∧ ∀ x y, setSign x * setSign y * A x y = e * A x y := by
  constructor
  · rintro (h | h)
    · refine ⟨1, one_mul 1, fun x y => ?_⟩
      rw [← parityOp_conj_apply, h, one_mul]
    · refine ⟨-1, by norm_num, fun x y => ?_⟩
      rw [← parityOp_conj_apply, h, Matrix.neg_apply, neg_one_mul]
  · rintro ⟨e, he, h⟩
    rcases mul_self_eq_one_iff.1 he with rfl | rfl
    · left
      ext x y
      rw [parityOp_conj_apply, h, one_mul]
    · right
      ext x y
      rw [parityOp_conj_apply, h, Matrix.neg_apply, neg_one_mul]

/-- For a matrix with a parity, the terms of `colExpr` vanish unless
`σ(α ∆ α') σ(β ∆ β') = 1`. -/
theorem colExpr_sign {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hA : HasParity A)
    (α α' β β' : Finset (Fin l)) :
    setSign (α ∆ α') * setSign (β ∆ β') * colExpr A α α' β β' = colExpr A α α' β β' := by
  obtain ⟨e, he, h⟩ := (hasParity_iff A).1 hA
  rw [colExpr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := h α (β ∆ {j})
  have h2 := h α' (β' ∆ {j})
  rw [setSign_symmDiff_single] at h1 h2
  rw [setSign_symmDiff, setSign_symmDiff]
  linear_combination (jwSign (β ∆ β') j) *
    ((-(setSign α' * setSign β')) * A α' (β' ∆ {j}) * h1 + e * A α (β ∆ {j}) * h2
      + A α (β ∆ {j}) * A α' (β' ∆ {j}) * he)

theorem rowExpr_sign {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hA : HasParity A)
    (α α' β β' : Finset (Fin l)) :
    setSign (α ∆ α') * setSign (β ∆ β') * rowExpr A α α' β β' = rowExpr A α α' β β' := by
  obtain ⟨e, he, h⟩ := (hasParity_iff A).1 hA
  rw [rowExpr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := h (α ∆ {j}) β
  have h2 := h (α' ∆ {j}) β'
  rw [setSign_symmDiff_single] at h1 h2
  rw [setSign_symmDiff, setSign_symmDiff]
  linear_combination (jwSign (α ∆ α') j) *
    ((-(setSign α' * setSign β')) * A (α' ∆ {j}) β' * h1 + e * A (α ∆ {j}) β * h2
      + A (α ∆ {j}) β * A (α' ∆ {j}) β' * he)

/-- The commutation of `A ⊗ A` with `Λ_l`, entrywise. -/
theorem commute_iff_entries (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    lambdaOp l * (A ⊗ₖ A) = (A ⊗ₖ A) * lambdaOp l ↔
      ∀ α α' β β', rowExpr A α α' β β' = colExpr A α α' β β' := by
  constructor
  · intro h α α' β β'
    rw [← lambdaOp_mul_kronecker_apply, ← kronecker_mul_lambdaOp_apply, h]
  · intro h
    ext ⟨α, α'⟩ ⟨β, β'⟩
    rw [lambdaOp_mul_kronecker_apply, kronecker_mul_lambdaOp_apply, h]


end SymPlGH.Paper.MatchgateCycles
