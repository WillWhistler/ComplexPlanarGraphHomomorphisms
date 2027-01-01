module

public import SymPlGH.Paper.OrderEightFamily.CoreBridge
public import SymPlGH.Paper.OrderEightFamily.CoreSearchPhase

/-!
# The classification of cores

**Theorem (cores).** A core `K` of order `n ≤ 8` (symmetric, entries in `{±1, ±i}`, first row
and column `1`, rows pairwise orthogonal or equal) for which the values of the path with two edges
and a loop at the inner vertex (`∑_z K_{xz} K_{yz} K_{zz}`) and of the path of two double edges
(`∑_z K_{xz}² K_{yz}²`) are torsion is, after a renumbering of the colours fixing `0`, one of the
twelve cores `i ^ (xᵀ b y)` with `m` twin classes, the colour `x` in the class `x mod m`.

The proof. The entrywise square `S` of `K` is a real core (`isCore_sq`, from the second path), so
after a renumbering it is `(-1) ^ F(x mod 2ᵏ, y mod 2ᵏ)` for a nondegenerate symmetric bilinear
form `F` in normal form on `𝔽₂ᵏ` (`real_core`). If `k = 0`, `K` is real and `real_core` applies to
`K` itself. Otherwise every entry of `K` is `i ^ F(…)` up to a sign, and the search over such
cores (`phase_search`) leaves one of the twelve cores, or a core whose first path value has two
nonzero entries of different absolute values, which is excluded by the first path.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

open SymPlGH.Paper.OrderEightFamily
open scoped ComplexConjugate

/-! ### The tables of forms -/

theorem coreBilinear_eq (b : List (ZMod 4)) (u v : ℕ) :
    coreBilinear b u v =
      b.getD 0 0 * OrderEightFamily.bit u 0 * OrderEightFamily.bit v 0 + b.getD 1 0 * OrderEightFamily.bit u 0 * OrderEightFamily.bit v 1 +
        b.getD 2 0 * OrderEightFamily.bit u 0 * OrderEightFamily.bit v 2 + b.getD 1 0 * OrderEightFamily.bit u 1 * OrderEightFamily.bit v 0 +
        b.getD 3 0 * OrderEightFamily.bit u 1 * OrderEightFamily.bit v 1 + b.getD 4 0 * OrderEightFamily.bit u 1 * OrderEightFamily.bit v 2 +
        b.getD 2 0 * OrderEightFamily.bit u 2 * OrderEightFamily.bit v 0 + b.getD 4 0 * OrderEightFamily.bit u 2 * OrderEightFamily.bit v 1 +
        b.getD 5 0 * OrderEightFamily.bit u 2 * OrderEightFamily.bit v 2 := by
  simp only [coreBilinear, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- The real forms are among the twelve cores. -/
theorem real_table {kp : ℕ} (hkp : kp ∈ [0, 1, 2, 3]) {form : ℕ} (hform : form ∈ formsOf kp) :
    ∃ b, (b, 2 ^ kp) ∈ twelveCores ∧ ∀ u, u < 8 → ∀ v, v < 8 →
      coreBilinear b u v = ((2 * realForm kp form u v : ℕ) : ZMod 4) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
  rcases hkp with rfl | rfl | rfl | rfl
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    refine ⟨[0, 0, 0, 0, 0, 0], by decide, ?_⟩
    simp only [coreBilinear_eq]; decide
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    refine ⟨[2, 0, 0, 0, 0, 0], by decide, ?_⟩
    simp only [coreBilinear_eq]; decide
  · simp only [formsOf, List.mem_cons, List.not_mem_nil, or_false] at hform
    rcases hform with rfl | rfl
    · refine ⟨[0, 2, 0, 0, 0, 0], by decide, ?_⟩
      simp only [coreBilinear_eq]; decide
    · refine ⟨[2, 2, 0, 0, 0, 0], by decide, ?_⟩
      simp only [coreBilinear_eq]; decide
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    refine ⟨[0, 0, 2, 2, 0, 0], by decide, ?_⟩
    simp only [coreBilinear_eq]; decide

/-- The forms of the search are the twelve cores. -/
theorem phaseTable : ∀ bm ∈ twelveForms, (bm.1.map (Nat.cast : ℕ → ZMod 4), bm.2) ∈ twelveCores ∧
    0 < bm.2 ∧ bm.2 ≤ 8 ∧ ∀ u, u < 8 → ∀ v, v < 8 →
      coreBilinear (bm.1.map (Nat.cast : ℕ → ZMod 4)) u v = ((bitForm bm.1 u v : ℕ) : ZMod 4) := by
  simp only [coreBilinear_eq]
  decide

theorem realForm_lt (kp form u v : ℕ) : realForm kp form u v < 2 := by
  unfold realForm
  split <;> omega

/-! ### The matrix of exponents of a core -/

theorem expMat_zero {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K) :
    ∀ y, y < n → expMat K 0 y = 0 := by
  intro y hy
  have := expMat_apply K 0 ⟨y, hy⟩
  simp only [Fin.val_zero] at this
  simp only [this, hK.first, expOf, ite_true]

theorem expMat_symm {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K) :
    ∀ x y, x < n → y < n → expMat K x y = expMat K y x := by
  intro x y hx hy
  have h1 := expMat_apply K ⟨x, hx⟩ ⟨y, hy⟩
  have h2 := expMat_apply K ⟨y, hy⟩ ⟨x, hx⟩
  simp only at h1 h2
  rw [h1, h2, hK.symm]

/-! ### The path with a loop -/

theorem ipow_eq_re_im (e : ℕ) : Complex.I ^ e = (ipowRe e : ℂ) + (ipowIm e : ℂ) * Complex.I := by
  rw [← ipow_mod]
  unfold ipowRe ipowIm
  have := Nat.mod_lt e (show 0 < 4 by norm_num)
  generalize e % 4 = d at this ⊢
  interval_cases d <;> simp [pow_succ]

theorem loopPathValue_eq {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (y : Fin n) :
    loopPathValue K ![0, y] =
      ((loopPathRow n (rowsOf n (expMat K) n) y).1 : ℂ) +
        ((loopPathRow n (rowsOf n (expMat K) n) y).2 : ℂ) * Complex.I := by
  rw [loopPathRow_eq]
  simp only [List.map_map, Int.cast_list_sum, List.map_map]
  rw [← List.sum_map_mul_right, ← List.sum_map_add, listSum_range, Finset.sum_range,
    loopPathValue]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [entry_rowsOf (NeZero.pos n) z.2, entry_rowsOf y.2 z.2, entry_rowsOf z.2 z.2,
    ← ipow_eq_re_im, pow_add, pow_add]
  have e0 := ipow_expMat hK.entry 0 z
  have ey := ipow_expMat hK.entry y z
  have ez := ipow_expMat hK.entry z z
  simp only [Fin.val_zero] at e0
  rw [e0, ey, ez]

theorem loopPath_contradiction {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℂ} (hK : IsCore K)
    (hF6 : SymPlGH.HasTorsionRatios (loopPathValue K))
    (h : loopPathFails n (rowsOf n (expMat K) n) = true) : False := by
  obtain ⟨y, y', hy, hy', h1, h2, h3⟩ := loopPathFails_spec h
  have hv := loopPathValue_eq hK ⟨y, hy⟩
  have hv' := loopPathValue_eq hK ⟨y', hy'⟩
  simp only at hv hv'
  generalize loopPathRow n (rowsOf n (expMat K) n) y = a at h1 h3 hv
  generalize loopPathRow n (rowsOf n (expMat K) n) y' = a' at h2 h3 hv'
  have hne : ∀ p : ℤ × ℤ, p ≠ (0, 0) → (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 0 := by
    intro p hp he
    apply hp
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp at hre him
    exact Prod.ext hre him
  have ha := hne a h1
  have ha' := hne a' h2
  rw [← hv] at ha
  rw [← hv'] at ha'
  have hn := isOfFinOrder_norm ha' (hF6 _ _ ha ha')
  rw [hv, hv'] at hn
  have hsq := congrArg (· ^ 2) hn
  simp only [← Complex.normSq_eq_norm_sq] at hsq
  simp [Complex.normSq_apply] at hsq
  apply h3
  exact_mod_cast hsq

theorem hasTorsionRatios_perm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (σ : Equiv.Perm (Fin n))
    (h : SymPlGH.HasTorsionRatios (loopPathValue K)) :
    SymPlGH.HasTorsionRatios (loopPathValue fun x y => K (σ x) (σ y)) := by
  have he : ∀ p, loopPathValue (fun x y => K (σ x) (σ y)) p = loopPathValue K (σ ∘ p) := by
    intro p
    simp only [loopPathValue, Function.comp]
    exact Equiv.sum_comp σ (fun z => K (σ (p 0)) z * K (σ (p 1)) z * K z z)
  intro i j hi hj
  simp only [he] at hi hj ⊢
  exact h _ _ hi hj

/-! ### The theorem -/

end Cores

open Cores in
/-- **Theorem 50.23 (the twelve cores).** Let `A` be a core of order `n ≤ 8`, `Δ` the diagonal
matrix with the diagonal of `A` and `S` the entrywise square of `A`, and suppose that the matrices
`A Δ A` and `S Sᵀ` (the path values with a loop and with two double edges) are torsion. Then,
after a renumbering of the colours fixing `0`, `A` is one of the twelve cores. -/
theorem coreClassification : CoreClassification := by
  intro n _ h8 K hK hF6 hF7
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hSqReal : ∀ x y, K x y ^ 2 = 1 ∨ K x y ^ 2 = -1 := fun x y => sq_of_isFourthRoot (hK.entry x y)
  obtain ⟨kp, hkp, form, hform, hdvd, σ₁, hσ₁0, hσ₁⟩ := real_core h8 (isCore_sq hK hF7) hSqReal
  have hK₂ := isCore_perm hK σ₁ hσ₁0
  have hF6₂ := hasTorsionRatios_perm σ₁ hF6
  by_cases hk0 : kp = 0
  · -- `K` is real
    subst hk0
    have hreal : ∀ x y, K (σ₁ x) (σ₁ y) = 1 ∨ K (σ₁ x) (σ₁ y) = -1 := by
      intro x y
      have h := hσ₁ x y
      simp only [realForm, mul_zero, pow_zero] at h
      rcases hK.entry (σ₁ x) (σ₁ y) with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
    obtain ⟨kp', hkp', form', hform', hdvd', σ₂, hσ₂0, hσ₂⟩ := real_core h8 hK₂ hreal
    obtain ⟨b, hb, hbeq⟩ := real_table hkp' hform'
    have hkp8 : 2 ^ kp' ≤ 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp'
      rcases hkp' with rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨b, 2 ^ kp', hb, Nat.dvd_of_mod_eq_zero hdvd', σ₂.trans σ₁, by simp [hσ₂0, hσ₁0],
      fun x y => ?_⟩
    have hx := Nat.mod_lt x.val (Nat.two_pow_pos kp')
    have hy := Nat.mod_lt y.val (Nat.two_pow_pos kp')
    simp only [Equiv.trans_apply, canonicalCore, ofExponents]
    rw [hσ₂ x y, hbeq _ (by omega) _ (by omega), cpow_natCast]
  · -- a parity form of dimension `kp ≥ 1`
    have hkp' : kp ∈ [1, 2, 3] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp ⊢
      omega
    obtain ⟨K₂, hK₂def⟩ : ∃ K₂ : Matrix (Fin n) (Fin n) ℂ, K₂ = fun x y => K (σ₁ x) (σ₁ y) :=
      ⟨_, rfl⟩
    rw [← hK₂def] at hK₂ hF6₂
    have hσ₁' : ∀ x y, K₂ x y ^ 2 = Complex.I ^ (2 * realForm kp form (x.val % 2 ^ kp)
        (y.val % 2 ^ kp)) := by
      intro x y; rw [hK₂def]; exact hσ₁ x y
    have hbase : ∀ x y, x < n → y < n → expMat K₂ x y = blockBase kp form x y % 4 ∨
        expMat K₂ x y = (blockBase kp form x y + 2) % 4 := by
      intro x y hx hy
      have h := hσ₁' ⟨x, hx⟩ ⟨y, hy⟩
      have hE := ipow_expMat hK₂.entry ⟨x, hx⟩ ⟨y, hy⟩
      rw [← hE, ← pow_mul, ← ipow_mod, ← ipow_mod (2 * _)] at h
      have := ipow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h
      have hlt := expMat_lt K₂ x y
      have hrf := realForm_lt kp form (x % 2 ^ kp) (y % 2 ^ kp)
      simp only [blockBase]
      simp only at this
      omega
    have hsearch := phase_search hn1 h8 hkp' hform hdvd
    rw [← rowsOf_one (expMat_zero hK₂)] at hsearch
    have hleaf := search_sound _ keepAll _ n (expMat K₂) (expMat_symm hK₂) hbase (fun _ _ => rfl)
      (rowsCompatible_of_isCore hK₂) (n - 1) 1 (by omega) hsearch
    rcases phaseLeaf_spec hleaf with ⟨bm, hbm, π, hπ⟩ | hfail
    · obtain ⟨hlen, hlt, hall, hπ0, hdvd', hent⟩ := verifyArrangement_spec hπ
      obtain ⟨σ₃, hσ₃⟩ := exists_perm_of_list hlen hlt hall
      have hσ₃0 : σ₃ 0 = 0 := Fin.ext (by rw [hσ₃]; simpa using hπ0)
      obtain ⟨hmem, hm0, hm8, hbeq⟩ := Cores.phaseTable bm hbm
      refine ⟨_, _, hmem, Nat.dvd_of_mod_eq_zero hdvd', σ₃.trans σ₁, by simp [hσ₃0, hσ₁0],
        fun x y => ?_⟩
      have hx := Nat.mod_lt x.val hm0
      have hy := Nat.mod_lt y.val hm0
      have h := hent x y x.2 y.2
      rw [← hσ₃ x, ← hσ₃ y, entry_rowsOf (σ₃ x).2 (σ₃ y).2] at h
      simp only [Equiv.trans_apply, canonicalCore, ofExponents]
      rw [hbeq _ (by omega) _ (by omega), cpow_natCast, ← h, ipow_expMat hK₂.entry, hK₂def]
    · exact (loopPath_contradiction hK₂ hF6₂ hfail).elim

end SymPlGH.Paper.OrderEightFamily
