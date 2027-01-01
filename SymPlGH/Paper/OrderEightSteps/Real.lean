module

public import SymPlGH.Paper.OrderEightFamily.CoreTheorem

@[expose] public section

attribute [local simp] Function.swap

/-!
# Real cores are bilinear (Lemma 50.25) and the parity form (Lemma 50.26)

**Lemma 50.25.** A symmetric matrix `T` of order `r ≤ 8` with entries `±1`, first row and column
`1` and pairwise orthogonal rows has `r ∈ {1, 2, 4, 8}`, and the index set carries the structure of
a vector space over `𝔽₂`, the first index being its zero, such that `T(u, v) = (-1) ^ B(u, v)` for
a nondegenerate symmetric bilinear form `B`.

**Lemma 50.26.** A core `Â` of order `m ≤ 8` without twins for which `S Sᵀ` is torsion (`S` the
entrywise square of `Â`) has a number `k` with `2ᵏ ∣ m`, a map `ν` of the colours onto `𝔽₂ᵏ` with
`ν(0) = 0` all of whose fibres have `m / 2ᵏ` elements, a nondegenerate symmetric bilinear form `B`
on `𝔽₂ᵏ` and a symmetric matrix `P` with entries `±1` and first row `1` such that
`Â(x, z) = i ^ B(ν x, ν z) P(x, z)`.

Both rest on `Cores.real_core`, the classification of real cores of order at most eight: such a core
is, after a renumbering fixing `0`, the matrix `(-1) ^ F(x mod 2ᵏ, y mod 2ᵏ)` of one of the forms
`realForm k form`. Here `F` is read as the bilinear form of a symmetric matrix over `𝔽₂` with
nonzero determinant on the bit vectors of `x mod 2ᵏ`.
-/

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEightFamily.Cores
open scoped ComplexConjugate Matrix

/-! ### The forms `realForm` as bilinear forms on `𝔽₂ᵏ` -/

/-- The bit vector of `u` of length `k`. -/
def bitsOf (k : ℕ) (u : ℕ) : Fin k → ZMod 2 := fun i => ((u / 2 ^ i.val % 2 : ℕ) : ZMod 2)

/-- The matrix over `𝔽₂` of the form `realForm k form`. -/
def formMatrix : (k : ℕ) → ℕ → Matrix (Fin k) (Fin k) (ZMod 2)
  | 0, _ => 0
  | 1, _ => !![1]
  | 2, 0 => !![0, 1; 1, 0]
  | 2, _ => !![1, 1; 1, 0]
  | 3, _ => !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  | _ + 4, _ => 0

/-- The bilinear form of `realForm k form`. -/
noncomputable def formBilin (k form : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin k → ZMod 2) :=
  Matrix.toBilin' (formMatrix k form)

theorem formMatrix_isSymm {k form : ℕ} (hk : k ∈ [0, 1, 2, 3]) (hform : form ∈ formsOf k) :
    (formMatrix k form).IsSymm := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact Matrix.ext fun i _ => i.elim0
  · simp only [formMatrix]; exact Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
  · simp only [formsOf, List.mem_cons, List.not_mem_nil, or_false] at hform
    rcases hform with rfl | rfl
    · simp only [formMatrix]
      exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
    · simp only [formMatrix]
      exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · simp only [formMatrix]
    exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

theorem formMatrix_det {k form : ℕ} (hk : k ∈ [0, 1, 2, 3]) (hform : form ∈ formsOf k) :
    (formMatrix k form).det ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp [formMatrix]
  · simp [formMatrix]
  · simp only [formsOf, List.mem_cons, List.not_mem_nil, or_false] at hform
    rcases hform with rfl | rfl
    · simp only [formMatrix, Matrix.det_fin_two_of]; decide
    · simp only [formMatrix, Matrix.det_fin_two_of]; decide
  · simp only [formMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    decide

theorem formBilin_isSymm {k form : ℕ} (hk : k ∈ [0, 1, 2, 3]) (hform : form ∈ formsOf k) :
    (formBilin k form).IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.2 (formMatrix_isSymm hk hform)

theorem formBilin_nondegenerate {k form : ℕ} (hk : k ∈ [0, 1, 2, 3]) (hform : form ∈ formsOf k) :
    (formBilin k form).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 (formMatrix_det hk hform)

theorem formBilin_apply (k form : ℕ) (u v : Fin k → ZMod 2) :
    formBilin k form u v = ∑ i, ∑ j, u i * formMatrix k form i j * v j :=
  Matrix.toBilin'_apply' _ _ _ |>.trans (by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- The form `realForm k form` on codes below `2ᵏ` is `formBilin` on their bit vectors. -/
theorem formBilin_bitsOf {k form : ℕ} (hk : k ∈ [0, 1, 2, 3]) (hform : form ∈ formsOf k) :
    ∀ u, u < 2 ^ k → ∀ v, v < 2 ^ k →
      formBilin k form (bitsOf k u) (bitsOf k v) = (realForm k form u v : ZMod 2) := by
  simp only [formBilin_apply]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    decide
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    decide
  · simp only [formsOf, List.mem_cons, List.not_mem_nil, or_false] at hform
    rcases hform with rfl | rfl <;> decide
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    decide

theorem bitsOf_injective {k : ℕ} (hk : k ∈ [0, 1, 2, 3]) :
    ∀ u, u < 2 ^ k → ∀ v, v < 2 ^ k → bitsOf k u = bitsOf k v → u = v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem bitsOf_mod {k : ℕ} (hk : k ∈ [0, 1, 2, 3]) (u : ℕ) (hu : u < 8) :
    bitsOf k (u % 2 ^ k) = bitsOf k u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  revert u
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem bitsOf_zero (k : ℕ) : bitsOf k 0 = 0 := by
  funext i; simp [bitsOf]

/-- `i ^ (2 a) = (-1) ^ a` for a bit `a`, and the bit is `a` read in `𝔽₂`. -/
theorem ipow_two_mul_realForm (a : ℕ) (ha : a < 2) :
    Complex.I ^ (2 * a) = (-1 : ℂ) ^ ((a : ZMod 2).val) := by
  interval_cases a
  · simp
  · rw [show (((1 : ℕ) : ZMod 2)).val = 1 from rfl]; simp

theorem realForm_lt' (kp form u v : ℕ) : realForm kp form u v < 2 := realForm_lt kp form u v

theorem card_bitsOf_fibre {m kp : ℕ} (hm1 : 1 ≤ m) (h8 : m ≤ 8) (hkp : kp ∈ [0, 1, 2, 3])
    (hdvd : m % 2 ^ kp = 0) (v : Fin kp → ZMod 2) :
    (Finset.univ.filter fun x : Fin m => bitsOf kp x.val = v).card = m / 2 ^ kp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
  revert v
  rcases hkp with rfl | rfl | rfl | rfl <;> interval_cases m <;>
    first | exact absurd hdvd (by decide) | decide

/-! ### Lemma 50.25 -/

/-- **Real cores are bilinear** (Lemma 50.25). Let `T` be a symmetric matrix of order `r ≤ 8`
with entries `±1`, with first row and first column `1` and with pairwise orthogonal rows. Then
`r ∈ {1, 2, 4, 8}`, and the index set has the structure of a vector space over `𝔽₂` (a bijection
`e` with `𝔽₂ᵏ`), with the first index as its zero, such that `T(u, v) = (-1) ^ B(u, v)` for a
nondegenerate symmetric bilinear form `B`. -/
theorem real_cores_bilinear {r : ℕ} [NeZero r] (h8 : r ≤ 8) (T : Matrix (Fin r) (Fin r) ℂ)
    (hsymm : ∀ x y, T x y = T y x) (hpm : ∀ x y, T x y = 1 ∨ T x y = -1)
    (hfirst : ∀ y, T 0 y = 1)
    (horth : ∀ x y, x ≠ y → ∑ z, T x z * conj (T y z) = 0) :
    (r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8) ∧ ∃ k : ℕ, r = 2 ^ k ∧
      ∃ e : Fin r ≃ (Fin k → ZMod 2), e 0 = 0 ∧
        ∃ B : LinearMap.BilinForm (ZMod 2) (Fin k → ZMod 2), B.IsSymm ∧ B.Nondegenerate ∧
          ∀ u v, T u v = (-1) ^ (B (e u) (e v)).val := by
  have hent : ∀ x y, IsFourthRoot (T x y) := fun x y => by
    rcases hpm x y with h | h <;> simp [IsFourthRoot, h]
  have hpm1 : ∀ x z, T x z * conj (T x z) = 1 := fun x z => by
    rcases hpm x z with h | h <;> simp [h]
  have hK : IsCore T := by
    refine ⟨hsymm, hent, hfirst, fun x y => ?_⟩
    by_cases hxy : x = y
    · exact Or.inr fun z => by rw [hxy]
    · exact Or.inl (horth x y hxy)
  obtain ⟨kp, hkp, form, hform, hdvd, σ, hσ0, hσ⟩ := real_core h8 hK hpm
  have hkp8 : 2 ^ kp ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl | rfl | rfl <;> norm_num
  have hpos : 0 < r := NeZero.pos r
  -- the order is `2 ^ kp`: otherwise the colours `σ 0` and `σ (2 ^ kp)` have equal rows
  have hr : r = 2 ^ kp := by
    by_contra hne
    have hlt : 2 ^ kp < r := by
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hdvd); omega
    have heq : ∀ z, T (σ 0) z = T (σ ⟨2 ^ kp, hlt⟩) z := by
      intro z
      have h1 := hσ 0 (σ.symm z)
      have h2 := hσ ⟨2 ^ kp, hlt⟩ (σ.symm z)
      simp only [Equiv.apply_symm_apply, Fin.val_zero, Nat.zero_mod, Nat.mod_self] at h1 h2
      rw [h1, h2]
    have hne' : σ 0 ≠ σ ⟨2 ^ kp, hlt⟩ := by
      intro h
      have := congrArg Fin.val (σ.injective h)
      simp at this
      exact absurd this (by positivity)
    have h := horth _ _ hne'
    simp only [heq, hpm1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    exact absurd h (by exact_mod_cast hpos.ne')
  subst hr
  have hkp' := hkp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp'
  refine ⟨by rcases hkp' with rfl | rfl | rfl | rfl <;> simp, kp, rfl, ?_⟩
  -- the bit vectors of the renumbered colours
  have hinj : Function.Injective fun x : Fin (2 ^ kp) => bitsOf kp (σ.symm x).val := by
    intro x y h
    exact σ.symm.injective (Fin.ext (bitsOf_injective hkp _ (σ.symm x).2 _ (σ.symm y).2 h))
  have hcard : Fintype.card (Fin (2 ^ kp)) = Fintype.card (Fin kp → ZMod 2) := by
    simp [ZMod.card]
  let e : Fin (2 ^ kp) ≃ (Fin kp → ZMod 2) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩)
  refine ⟨e, ?_, formBilin kp form, formBilin_isSymm hkp hform,
    formBilin_nondegenerate hkp hform, fun u v => ?_⟩
  · show bitsOf kp (σ.symm 0).val = 0
    have : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hσ0]
    rw [this, Fin.val_zero, bitsOf_zero]
  · show T u v = (-1) ^ (formBilin kp form (bitsOf kp (σ.symm u).val)
      (bitsOf kp (σ.symm v).val)).val
    have h := hσ (σ.symm u) (σ.symm v)
    simp only [Equiv.apply_symm_apply, Nat.mod_eq_of_lt (σ.symm u).2,
      Nat.mod_eq_of_lt (σ.symm v).2] at h
    rw [h, formBilin_bitsOf hkp hform _ (σ.symm u).2 _ (σ.symm v).2,
      ipow_two_mul_realForm _ (realForm_lt _ _ _ _)]

/-! ### Lemma 50.26 -/

/-- **The parity form** (Lemma 50.26). Let `Â` be a core of order `m ≤ 8` without twins, on the
colours `X`, whose entrywise square `S` has a torsion matrix `S Sᵀ`. Then there are a number `k`
with `2ᵏ ∣ m`, a map `ν` of `X` onto `V = 𝔽₂ᵏ` with `ν 0 = 0` all of whose fibres have `m / 2ᵏ`
elements, a
nondegenerate symmetric bilinear form `B` on `V`, and a symmetric matrix `P` with entries `±1`
and first row `1` such that `Â(x, z) = i ^ B(ν x, ν z) P(x, z)`, the value of `B` read as `0` or
`1`. -/
theorem parity_form {m : ℕ} [NeZero m] (h8 : m ≤ 8) (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : IsCore K) (_htwins : ∀ x y, (∀ z, K x z = K y z) → x = y)
    (hSS : SymPlGH.HasTorsionRatios fun p : Fin 2 → Fin m =>
      ((Matrix.of fun x y => K x y ^ 2) * (Matrix.of fun x y => K x y ^ 2)ᵀ) (p 0) (p 1)) :
    ∃ k : ℕ, 2 ^ k ∣ m ∧ ∃ ν : Fin m → (Fin k → ZMod 2), Function.Surjective ν ∧ ν 0 = 0 ∧
      (∀ v, (Finset.univ.filter fun x => ν x = v).card = m / 2 ^ k) ∧
      ∃ B : LinearMap.BilinForm (ZMod 2) (Fin k → ZMod 2), B.IsSymm ∧ B.Nondegenerate ∧
        ∃ P : Matrix (Fin m) (Fin m) ℂ, (∀ x y, P x y = P y x) ∧ (∀ x y, P x y = 1 ∨ P x y = -1) ∧
          (∀ z, P 0 z = 1) ∧
          ∀ x z, K x z = Complex.I ^ (B (ν x) (ν z)).val * P x z := by
  have hF7 : SymPlGH.HasTorsionRatios (doublePathValue K) := by
    have he : doublePathValue K = fun p : Fin 2 → Fin m =>
        ((Matrix.of fun x y => K x y ^ 2) * (Matrix.of fun x y => K x y ^ 2)ᵀ) (p 0) (p 1) := by
      funext p
      simp [doublePathValue, Matrix.mul_apply]
    rw [he]; exact hSS
  have hS := isCore_sq hK hF7
  have hSpm : ∀ x y, K x y ^ 2 = 1 ∨ K x y ^ 2 = -1 := fun x y => sq_of_isFourthRoot (hK.entry x y)
  obtain ⟨kp, hkp, form, hform, hdvd, σ, hσ0, hσ⟩ := real_core h8 hS hSpm
  have hkp' := hkp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp'
  have hdvd' : 2 ^ kp ∣ m := Nat.dvd_of_mod_eq_zero hdvd
  set ν : Fin m → (Fin kp → ZMod 2) := fun x => bitsOf kp (σ.symm x).val with hν
  have hσs0 : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hσ0]
  -- the parity form on the colours
  have hB : ∀ x z, K x z ^ 2 = Complex.I ^ (2 * (formBilin kp form (ν x) (ν z)).val) := by
    intro x z
    have h := hσ (σ.symm x) (σ.symm z)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, hν]
    simp only
    rw [← bitsOf_mod hkp _ (by have := (σ.symm x).2; omega),
      ← bitsOf_mod hkp (σ.symm z).val (by have := (σ.symm z).2; omega),
      formBilin_bitsOf hkp hform _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity)),
      ZMod.val_natCast, Nat.mod_eq_of_lt (realForm_lt _ _ _ _)]
  -- the fibres
  have hfib : ∀ v, (Finset.univ.filter fun x => ν x = v).card = m / 2 ^ kp := by
    intro v
    have hc : (Finset.univ.filter fun x => ν x = v).card =
        (Finset.univ.filter fun x : Fin m => bitsOf kp x.val = v).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) (fun x hx => ?_) (fun x _ y _ h => ?_)
        (fun y hy => ⟨σ y, ?_, ?_⟩)
      · simpa [hν] using hx
      · exact σ.symm.injective h
      · simpa [hν] using hy
      · simp
    rw [hc]
    exact card_bitsOf_fibre (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)) h8 hkp hdvd v
  refine ⟨kp, hdvd', ν, fun v => ?_, ?_, hfib, formBilin kp form, formBilin_isSymm hkp hform,
    formBilin_nondegenerate hkp hform, ?_⟩
  · have hpos : 0 < m / 2 ^ kp :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hdvd') (by positivity)
    have := hfib v
    rw [← this] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  · simp only [hν, hσs0, Fin.val_zero, bitsOf_zero]
  -- the matrix `P`
  have hI : ∀ b : ℕ, Complex.I ^ b ≠ 0 := fun b => pow_ne_zero _ Complex.I_ne_zero
  refine ⟨fun x z => K x z / Complex.I ^ (formBilin kp form (ν x) (ν z)).val, fun x y => ?_,
    fun x y => ?_, fun z => ?_, fun x z => ?_⟩
  · simp only
    rw [hK.symm, (formBilin_isSymm hkp hform).eq]
  · simp only
    set b := (formBilin kp form (ν x) (ν y)).val
    have hsq : (K x y / Complex.I ^ b) ^ 2 = 1 := by
      rw [div_pow, hB, ← pow_mul, mul_comm, div_self (hI _)]
    rcases (mul_self_eq_one_iff (a := K x y / Complex.I ^ b)).mp (by rw [← sq]; exact hsq) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · simp only [hK.first, hν, hσs0, Fin.val_zero, bitsOf_zero, map_zero, LinearMap.zero_apply,
      ZMod.val_zero, pow_zero, div_one]
  · simp only
    rw [mul_div_cancel₀ _ (hI _)]

end SymPlGH.Paper.OrderEightSteps
