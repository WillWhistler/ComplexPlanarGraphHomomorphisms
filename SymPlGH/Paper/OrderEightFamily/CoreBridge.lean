module

public import SymPlGH.Paper.OrderEightFamily.CoreDefs
public import SymPlGH.Paper.OrderEightFamily.CoreSearchSound
public import SymPlGH.Paper.OrderEightFamily.CoreSearchReal
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# From cores to matrices of exponents

A core `K` of order `n` (`IsCore`) is read as its matrix of exponents `expMat K`, `K x y = i ^ e`.

* `rowsCompatible_of_isCore`: the rows of the matrix of exponents pass the test of the search.
* `isCore_sq`: if the value of the path of two double edges is torsion, the entrywise square of a
  core is a core: two rows of the square are orthogonal or equal (the matrix `S Sᵀ` has the
  diagonal entries `n`, and its other nonzero entries have absolute value `n`).
* `real_core`: a real core of order at most eight is, after a renumbering of the colours fixing
  `0`, the matrix `(-1) ^ F(x mod 2ᵏ, y mod 2ᵏ)` of a nondegenerate symmetric bilinear form `F` in
  normal form on `𝔽₂ᵏ`, `2ᵏ` dividing `n`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

open SymPlGH.Paper.OrderEightFamily
open scoped ComplexConjugate

/-! ### Powers of `i` -/

theorem ipow_mod (a : ℕ) : Complex.I ^ (a % 4) = Complex.I ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem ipow_inj {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : Complex.I ^ a = Complex.I ^ b) :
    a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (norm_num [pow_succ, Complex.ext_iff] at h)

theorem ipow_mul_conj {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    Complex.I ^ a * conj (Complex.I ^ b) = Complex.I ^ ((a + 4 - b) % 4) := by
  interval_cases a <;> interval_cases b <;> norm_num [pow_succ]

theorem cpow_natCast (a : ℕ) : cpow (a : ZMod 4) = Complex.I ^ a := by
  rw [cpow, ZMod.val_natCast, ipow_mod]

open scoped Classical in
/-- The exponent `e < 4` of a fourth root of unity `i ^ e`. -/
noncomputable def expOf (z : ℂ) : ℕ :=
  if z = 1 then 0 else if z = Complex.I then 1 else if z = -1 then 2 else 3

theorem expOf_lt (z : ℂ) : expOf z < 4 := by
  unfold expOf; split_ifs <;> omega

theorem ipow_expOf {z : ℂ} (h : IsFourthRoot z) : Complex.I ^ expOf z = z := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [expOf, Complex.ext_iff, pow_succ]

/-! ### The matrix of exponents -/

/-- The matrix of exponents of a matrix with entries in `{±1, ±i}`, `0` outside the colours. -/
noncomputable def expMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (x y : ℕ) : ℕ :=
  if h : x < n ∧ y < n then expOf (K ⟨x, h.1⟩ ⟨y, h.2⟩) else 0

theorem expMat_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    expMat K x y = expOf (K x y) := by
  simp [expMat, x.2, y.2]

theorem expMat_lt {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (x y : ℕ) : expMat K x y < 4 := by
  unfold expMat; split
  · exact expOf_lt _
  · omega

theorem ipow_expMat {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK : ∀ x y, IsFourthRoot (K x y))
    (x y : Fin n) : Complex.I ^ expMat K x y = K x y := by
  rw [expMat_apply, ipow_expOf (hK x y)]

/-! ### Counting the differences of two rows -/

/-- The differences modulo `4` of two rows of exponents. -/
def diffs (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + 4 - y) % 4) a b

theorem tally_of_counts (a b : List ℕ) (c₀ c₁ c₂ c₃ : ℕ)
    (h : (c₁ + (diffs a b).count 1 = 0 ∧ c₂ + (diffs a b).count 2 = 0 ∧
        c₃ + (diffs a b).count 3 = 0) ∨
      (c₀ + (diffs a b).count 0 = c₂ + (diffs a b).count 2 ∧
        c₁ + (diffs a b).count 1 = c₃ + (diffs a b).count 3)) :
    tally a b c₀ c₁ c₂ c₃ = true := by
  induction a generalizing b c₀ c₁ c₂ c₃ with
  | nil =>
    simp only [diffs, List.zipWith_nil_left, List.count_nil, add_zero] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> simp_all [tally]
  | cons x a ih =>
    cases b with
    | nil =>
      simp only [diffs, List.zipWith_nil_right, List.count_nil, add_zero] at h
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> simp_all [tally]
    | cons y b =>
      have hd : (x + 4 - y) % 4 < 4 := Nat.mod_lt _ (by omega)
      simp only [diffs, List.zipWith_cons_cons, List.count_cons, beq_iff_eq] at h
      rw [tally]
      rcases (show (x + 4 - y) % 4 = 0 ∨ (x + 4 - y) % 4 = 1 ∨ (x + 4 - y) % 4 = 2 ∨
          (x + 4 - y) % 4 = 3 by omega) with hx | hx | hx | hx <;>
        rw [hx] at h ⊢ <;> apply ih <;> simp only [diffs] <;> simp at h <;> omega

theorem sum_ipow_list (l : List ℕ) (hl : ∀ d ∈ l, d < 4) :
    (l.map fun d => Complex.I ^ d).sum =
      ((l.count 0 : ℂ) - l.count 2) + ((l.count 1 : ℂ) - l.count 3) * Complex.I := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (List.mem_cons_of_mem _ he))]
    have hd := hl d List.mem_cons_self
    simp only [List.count_cons, beq_iff_eq]
    interval_cases d <;> simp [pow_succ] <;> ring

theorem listSum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem diffs_rowOf (n : ℕ) (E : ℕ → ℕ → ℕ) (x y : ℕ) :
    diffs (rowOf n E x) (rowOf n E y) = (List.range n).map fun z => (E x z + 4 - E y z) % 4 := by
  rw [diffs, rowOf, rowOf, List.zipWith_map, List.zipWith_self]

/-- The inner product of two rows of `K` from the counts of the differences of exponents. -/
theorem inner_eq_counts {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK : ∀ x y, IsFourthRoot (K x y))
    (x y : Fin n) :
    ∑ z, K x z * conj (K y z) =
      (((diffs (rowOf n (expMat K) x) (rowOf n (expMat K) y)).count 0 : ℂ) -
          (diffs (rowOf n (expMat K) x) (rowOf n (expMat K) y)).count 2) +
        (((diffs (rowOf n (expMat K) x) (rowOf n (expMat K) y)).count 1 : ℂ) -
          (diffs (rowOf n (expMat K) x) (rowOf n (expMat K) y)).count 3) * Complex.I := by
  rw [← sum_ipow_list]
  · rw [diffs_rowOf, List.map_map, listSum_range, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Function.comp]
    rw [← ipow_mul_conj (expMat_lt K _ _) (expMat_lt K _ _), ipow_expMat hK, ipow_expMat hK]
  · intro d hd
    rw [diffs_rowOf] at hd
    simp only [List.mem_map] at hd
    obtain ⟨z, _, rfl⟩ := hd
    exact Nat.mod_lt _ (by omega)

/-- The rows of the matrix of exponents of a core pass the test of the search. -/
theorem rowsCompatible_of_isCore {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    rowsCompatible (rowOf n (expMat K) x) (rowOf n (expMat K) y) = true := by
  apply tally_of_counts
  simp only [zero_add]
  rcases hK.rows ⟨x, hx⟩ ⟨y, hy⟩ with h | h
  · right
    rw [inner_eq_counts hK.entry] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨by exact_mod_cast sub_eq_zero.1 hre, by exact_mod_cast sub_eq_zero.1 him⟩
  · left
    have hz : ∀ d ∈ diffs (rowOf n (expMat K) x) (rowOf n (expMat K) y), d = 0 := by
      intro d hd
      rw [diffs_rowOf] at hd
      simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨z, hz, rfl⟩ := hd
      have := h ⟨z, hz⟩
      have he : expMat K x z = expMat K y z := by
        have h1 := expMat_apply K ⟨x, hx⟩ ⟨z, hz⟩
        have h2 := expMat_apply K ⟨y, hy⟩ ⟨z, hz⟩
        simp only at h1 h2
        rw [h1, h2, this]
      rw [he]
      have := expMat_lt K y z
      omega
    refine ⟨?_, ?_, ?_⟩ <;> rw [List.count_eq_zero] <;> intro hm <;> have := hz _ hm <;> omega

/-! ### The entrywise square of a core -/

theorem isOfFinOrder_norm {z w : ℂ} (hw : w ≠ 0) (h : IsOfFinOrder (z / w)) : ‖z‖ = ‖w‖ := by
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  have := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw)] at this
  exact this

theorem sq_of_isFourthRoot {z : ℂ} (h : IsFourthRoot z) : z ^ 2 = 1 ∨ z ^ 2 = -1 := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- If the value of the path of two double edges is torsion, the entrywise square of a core is a
core. -/
theorem isCore_sq {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (hF7 : SymPlGH.HasTorsionRatios (doublePathValue K)) :
    IsCore (fun x y => K x y ^ 2) := by
  refine ⟨fun x y => by rw [hK.symm], fun x y => ?_, fun x => by simp [hK.first], ?_⟩
  · rcases sq_of_isFourthRoot (hK.entry x y) with h | h <;> rw [h] <;> simp [IsFourthRoot]
  intro x y
  -- the terms `t z = K x z ^ 2 * K y z ^ 2` are `±1`
  let t : Fin n → ℝ := fun z => if K x z ^ 2 * K y z ^ 2 = 1 then 1 else -1
  have ht : ∀ z, K x z ^ 2 * K y z ^ 2 = (t z : ℂ) := by
    intro z
    simp only [t]
    split
    · next h => simp [h]
    · next h =>
      rcases sq_of_isFourthRoot (hK.entry x z) with h1 | h1 <;>
        rcases sq_of_isFourthRoot (hK.entry y z) with h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
        (try norm_num at h) <;> norm_num
  have hconj : ∀ z, K x z ^ 2 * conj (K y z ^ 2) = K x z ^ 2 * K y z ^ 2 := by
    intro z
    rcases sq_of_isFourthRoot (hK.entry y z) with h | h <;> rw [h] <;> simp
  have ht1 : ∀ z, t z = 1 ∨ t z = -1 := fun z => by simp only [t]; split <;> simp
  have ht0 : t 0 = 1 := by simp [t, hK.symm x 0, hK.symm y 0, hK.first]
  have hD : doublePathValue K ![x, y] = ((∑ z, t z : ℝ) : ℂ) := by
    simp only [doublePathValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ => ht z
  have hD0 : doublePathValue K ![0, 0] = (n : ℂ) := by
    simp [doublePathValue, hK.first]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [hconj]
  by_cases hz : doublePathValue K ![x, y] = 0
  · left
    simpa [doublePathValue] using hz
  · right
    have hnorm := isOfFinOrder_norm hn (hD0 ▸ hF7 ![x, y] ![0, 0] hz (hD0 ▸ hn))
    rw [hD, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs] at hnorm
    have hcard : (∑ _z : Fin n, (1 : ℝ)) = n := by simp
    have hall : ∀ z, t z = 1 := by
      rcases abs_eq (Nat.cast_nonneg n) |>.1 hnorm with h | h
      · have h0 : ∑ z, (1 - t z) = 0 := by rw [Finset.sum_sub_distrib, hcard, h, sub_self]
        intro z
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by
          rcases ht1 z with h | h <;> rw [h] <;> norm_num)).1 h0 z (Finset.mem_univ _)
        linarith
      · have h0 : ∑ z, (1 + t z) = 0 := by rw [Finset.sum_add_distrib, hcard, h, add_neg_cancel]
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by
          rcases ht1 z with h | h <;> rw [h] <;> norm_num)).1 h0 0 (Finset.mem_univ _)
        rw [ht0] at this
        norm_num at this
    intro z
    have h := ht z
    rw [hall z] at h
    rcases sq_of_isFourthRoot (hK.entry x z) with h1 | h1 <;>
      rcases sq_of_isFourthRoot (hK.entry y z) with h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
      norm_num at h

/-! ### Renumberings -/

theorem isCore_perm {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (σ : Equiv.Perm (Fin n)) (hσ : σ 0 = 0) : IsCore (fun x y => K (σ x) (σ y)) := by
  refine ⟨fun x y => hK.symm _ _, fun x y => hK.entry _ _, fun x => by simp [hσ, hK.first],
    fun x y => ?_⟩
  rcases hK.rows (σ x) (σ y) with h | h
  · left
    rw [← h]
    exact Equiv.sum_comp σ (fun z => K (σ x) z * conj (K (σ y) z))
  · exact Or.inr fun z => h _

/-- A permutation from a list of length `n` with entries below `n` containing every colour. -/
theorem exists_perm_of_list {n : ℕ} {π : List ℕ} (hlen : π.length = n) (hlt : ∀ x ∈ π, x < n)
    (hall : ∀ x, x < n → x ∈ π) : ∃ σ : Equiv.Perm (Fin n), ∀ x : Fin n, (σ x : ℕ) = π.getD x 0 := by
  have hget : ∀ x : Fin n, π.getD x 0 < n := by
    intro x
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hlt _ (List.getElem_mem _)
  let f : Fin n → Fin n := fun x => ⟨π.getD x 0, hget x⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (hall y y.2)
    refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
    simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite, fun x => rfl⟩

/-- A renumbering fixing `0` and `1` after which `g` is nondecreasing from `2` on. -/
theorem exists_sort_perm {n : ℕ} [NeZero n] (g : Fin n → ℕ) :
    ∃ τ : Equiv.Perm (Fin n), τ 0 = 0 ∧ (∀ h : 1 < n, τ ⟨1, h⟩ = ⟨1, h⟩) ∧
      ∀ z z' : Fin n, 2 ≤ z.val → z ≤ z' → g (τ z) ≤ g (τ z') := by
  let f : Fin n → ℕ := fun z => if z.val = 0 then 0 else if z.val = 1 then 1 else g z + 2
  obtain ⟨τ, hτdef⟩ : ∃ τ : Equiv.Perm (Fin n), τ = Tuple.sort f := ⟨_, rfl⟩
  have hmono : Monotone (f ∘ τ) := hτdef ▸ Tuple.monotone_sort f
  have hf0 : ∀ z, f z = 0 → z.val = 0 := by
    intro z hz; simp only [f] at hz; split_ifs at hz
    all_goals omega
  have hf1 : ∀ z, f z = 1 → z.val = 1 := by
    intro z hz; simp only [f] at hz; split_ifs at hz
    all_goals omega
  have hτ0 : τ 0 = 0 := by
    have := hmono (Fin.zero_le (τ.symm 0))
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    have h0 : f 0 = 0 := by simp [f]
    rw [h0] at this
    exact Fin.ext (hf0 _ (by omega))
  have hτ1 : ∀ h : 1 < n, τ ⟨1, h⟩ = ⟨1, h⟩ := by
    intro h
    have hne : τ.symm ⟨1, h⟩ ≠ 0 := by
      intro he
      have := congrArg τ he
      rw [Equiv.apply_symm_apply, hτ0] at this
      exact absurd (congrArg Fin.val this) (by simp)
    have hle : (⟨1, h⟩ : Fin n) ≤ τ.symm ⟨1, h⟩ := by
      rw [Fin.le_def]; exact Nat.one_le_iff_ne_zero.2 (fun h' => hne (Fin.ext h'))
    have := hmono hle
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    have h1 : f ⟨1, h⟩ = 1 := by simp [f]
    rw [h1] at this
    have hne0 : (τ ⟨1, h⟩).val ≠ 0 := by
      intro h0
      have : τ ⟨1, h⟩ = τ 0 := by rw [hτ0]; exact Fin.ext h0
      exact absurd (congrArg Fin.val (τ.injective this)) (by simp)
    have : f (τ ⟨1, h⟩) ≥ 1 := by simp only [f]; split_ifs <;> omega
    exact Fin.ext (hf1 _ (by omega))
  refine ⟨τ, hτ0, hτ1, fun z z' hz hzz' => ?_⟩
  have := hmono hzz'
  simp only [Function.comp] at this
  have hz' : 2 ≤ z'.val := le_trans hz hzz'
  have hlow : ∀ w : Fin n, 2 ≤ w.val → 2 ≤ (τ w).val := by
    intro w hw
    by_contra hlt
    rcases (show (τ w).val = 0 ∨ (τ w).val = 1 by omega) with h | h
    · have : τ w = τ 0 := by rw [hτ0]; exact Fin.ext h
      have := congrArg Fin.val (τ.injective this); simp at this; omega
    · have h1n : 1 < n := by have := (τ w).2; omega
      have : τ w = τ ⟨1, h1n⟩ := by rw [hτ1 h1n]; exact Fin.ext h
      have := congrArg Fin.val (τ.injective this); simp at this; omega
  have ha := hlow z hz
  have hb := hlow z' hz'
  simp only [f, show (τ z).val ≠ 0 by omega, show (τ z).val ≠ 1 by omega,
    show (τ z').val ≠ 0 by omega, show (τ z').val ≠ 1 by omega, ite_false] at this
  omega

/-! ### Real cores -/

/-- **Real cores.** A real core of order `n ≤ 8` is, after a renumbering of the colours fixing
`0`, the matrix `(-1) ^ F(x mod 2ᵏ, y mod 2ᵏ)` of one of the forms `realForm k form`, `2ᵏ`
dividing `n`. -/
theorem real_core {n : ℕ} [NeZero n] (h8 : n ≤ 8) {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (hreal : ∀ x y, K x y = 1 ∨ K x y = -1) :
    ∃ kp ∈ [0, 1, 2, 3], ∃ form ∈ formsOf kp, n % 2 ^ kp = 0 ∧ ∃ σ : Equiv.Perm (Fin n),
      σ 0 = 0 ∧ ∀ x y, K (σ x) (σ y) = Complex.I ^ (2 * realForm kp form (x.val % 2 ^ kp)
        (y.val % 2 ^ kp)) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  -- sort row `1` from column `2` on
  let g : Fin n → ℕ := fun z => if h : 1 < n then expOf (K ⟨1, h⟩ z) else 0
  obtain ⟨τ, hτ0, hτ1, hsort⟩ := exists_sort_perm g
  let K₁ : Matrix (Fin n) (Fin n) ℂ := fun x y => K (τ x) (τ y)
  have hK₁ : IsCore K₁ := isCore_perm hK τ hτ0
  let E := expMat K₁
  have hE0 : ∀ y, y < n → E 0 y = 0 := by
    intro y hy
    have := expMat_apply K₁ 0 ⟨y, hy⟩
    simp only [Fin.val_zero] at this
    simp only [E, this, hK₁.first, expOf, ite_true]
  have hsymm : ∀ x y, x < n → y < n → E x y = E y x := by
    intro x y hx hy
    have h1 := expMat_apply K₁ ⟨x, hx⟩ ⟨y, hy⟩
    have h2 := expMat_apply K₁ ⟨y, hy⟩ ⟨x, hx⟩
    simp only at h1 h2
    simp only [E, h1, h2, hK₁.symm]
  have hbase : ∀ x y, x < n → y < n → E x y = (fun _ _ => 0) x y % 4 ∨
      E x y = ((fun _ _ => 0) x y + 2) % 4 := by
    intro x y hx hy
    have h1 := expMat_apply K₁ ⟨x, hx⟩ ⟨y, hy⟩
    simp only at h1
    simp only [E, h1]
    rcases hreal (τ ⟨x, hx⟩) (τ ⟨y, hy⟩) with h | h <;> simp only [K₁, h] <;>
      norm_num [expOf, Complex.ext_iff]
  have hkeep : ∀ x, x < n → keepSorted x (rowOf n E x) = true := by
    intro x hx
    simp only [keepSorted, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    by_cases h1 : x = 1
    · right
      subst h1
      intro z hz
      simp only [rowOf, List.length_map, List.length_range] at hz
      rw [getD_rowOf (by omega), getD_rowOf (by omega)]
      have hs := hsort ⟨z + 2, by omega⟩ ⟨z + 3, by omega⟩ (by simp) (by simp [Fin.le_def])
      have e1 := expMat_apply K₁ ⟨1, hx⟩ ⟨z + 2, by omega⟩
      have e2 := expMat_apply K₁ ⟨1, hx⟩ ⟨z + 3, by omega⟩
      simp only at e1 e2
      simp only [E, e1, e2, K₁, hτ1 hx]
      simpa [g, hx] using hs
    · exact Or.inl h1
  have hcomp := rowsCompatible_of_isCore hK₁
  have hsearch := real_search hn1 h8
  rw [← rowsOf_one hE0] at hsearch
  have hleaf := search_sound _ _ _ n E hsymm hbase hkeep hcomp (n - 1) 1 (by omega) hsearch
  obtain ⟨kp, hkp, form, hform, π, hπ⟩ := realLeaf_spec hleaf
  obtain ⟨hlen, hlt, hall, hπ0, hdvd, hent⟩ := verifyArrangement_spec hπ
  obtain ⟨σ, hσ⟩ := exists_perm_of_list hlen hlt hall
  have hσ0 : σ 0 = 0 := Fin.ext (by rw [hσ]; simpa using hπ0)
  refine ⟨kp, hkp, form, hform, hdvd, σ.trans τ, by simp [hσ0, hτ0], fun x y => ?_⟩
  have h := hent x y x.2 y.2
  rw [← hσ x, ← hσ y, entry_rowsOf (σ x).2 (σ y).2] at h
  simp only [Equiv.trans_apply]
  rw [← h]
  have := ipow_expMat hK₁.entry (σ x) (σ y)
  simp only [E] at this ⊢
  rw [this]

end SymPlGH.Paper.OrderEightFamily.Cores
