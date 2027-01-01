module

public import SymPlGH.FiniteType.Pump
public import SymPlGH.Problem.NumberFieldRoots

/-!
# Lemma 26.4 as printed

`SymPlGH.FiniteType.capFactor_mem_factorSet_or_pump_full`: Lemma 26.4 (the two closings of an
array), for an array `h(x, y, c)` with `x, y` in a set `Ω` of `q` elements and `c` in a further
arbitrary finite set, with the set of the possible closing ratios fixed by `q` and the number
field before `Ω` and the array, and its size bound `2^{q²} (1 + τ)^{q²}`, `τ` the number of roots
of unity of the number field.

* `arrayNormMat h`, `arrayGramMat h`: the norm matrix `nm_h` and the Gram matrix `gm_h` of the
  closing (Section 26); `arrayGramSchur h = gm_h ∘ conj gm_h` as a real matrix.
* `arrayClose h`, `arrayClosingRatio h`: the closing `c ↦ ∑ₓ h(x, x, c)` and the closing ratio
  `cr(h) = ‖closing‖² / ‖h‖²`.
* `factorSet_equiv`: the set `factorSet C U` depends on `C` only through its number of elements.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

universe u

section FactorSet

/-- The factor set only grows along a bijection of the colour sets. -/
theorem factorSet_subset_of_equiv {C C' : Type*} [Fintype C] [Fintype C'] (e : C ≃ C')
    (U : Set ℂ) : factorSet C U ⊆ factorSet C' U := by
  classical
  rintro r ⟨⟨s, E⟩, -, rfl⟩
  refine ⟨(s.map (e.prodCongr e).toEmbedding, fun x y => E (e.symm x) (e.symm y)),
    Set.mem_univ _, ?_⟩
  have hs : (∑ x, ∑ y, ((E (e.symm x) (e.symm y) : ℂ))) = ∑ x, ∑ y, ((E x y : ℂ)) :=
    (Fintype.sum_equiv e.symm (fun x => ∑ y, ((E (e.symm x) (e.symm y) : ℂ)))
      (fun x => ∑ y, ((E x (e.symm y) : ℂ))) (fun x => rfl)).trans
      (Finset.sum_congr rfl fun x _ => Fintype.sum_equiv e.symm (fun y => ((E x (e.symm y) : ℂ)))
        (fun y => ((E x y : ℂ))) (fun y => rfl))
  simp only [Finset.card_map]
  rw [hs]

/-- **The factor set depends on the number of colours only.** -/
theorem factorSet_equiv {C C' : Type*} [Fintype C] [Fintype C'] (e : C ≃ C') (U : Set ℂ) :
    factorSet C U = factorSet C' U :=
  (factorSet_subset_of_equiv e U).antisymm (factorSet_subset_of_equiv e.symm U)

/-- The ratio of the entry sums of a uniform nonnegative matrix `b` and of a matrix `D` with the
diagonal of `b`, zero when the diagonal of `b` is, and with all ratios of nonzero entries in `U`,
lies in `factorSet C U`. -/
theorem ratio_mem_factorSet_of_uniform {C : Type*} [Fintype C] (U : Set ℂ) (b : Matrix C C ℝ)
    (D : Matrix C C ℂ) (β : ℝ) (hβ : 0 < β) (hunif : ∀ x y, b x y = 0 ∨ b x y = β)
    (hdiag : ∀ x, D x x = (b x x : ℂ)) (hzero : (∀ x, b x x = 0) → D = 0)
    (hD : RatiosIn U D) :
    (∑ x, ∑ y, D x y).re / (∑ x, ∑ y, b x y) ∈ factorSet C U := by
  classical
  by_cases hd : ∃ x0, b x0 x0 ≠ 0
  · obtain ⟨x0, hx0⟩ := hd
    have hbx0 : b x0 x0 = β := (hunif x0 x0).resolve_left hx0
    let s : Finset (C × C) := Finset.univ.filter fun p => b p.1 p.2 ≠ 0
    have hsumB : (∑ x, ∑ y, b x y) = β * s.card := by
      have h1 : ∀ x y, b x y = if b x y ≠ 0 then β else 0 := by
        intro x y
        by_cases h : b x y ≠ 0
        · rw [ite_eq_left h]
          exact (hunif x y).resolve_left h
        · rw [ite_eq_right h]
          exact not_not.mp h
      rw [← Finset.sum_product' (f := fun x y => b x y)]
      simp only [Finset.univ_product_univ]
      rw [Finset.sum_congr rfl fun p _ => h1 p.1 p.2, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hDx0 : D x0 x0 = (β : ℂ) := by rw [hdiag, hbx0]
    let E : C → C → (insert (0 : ℂ) U : Set ℂ) := fun x y =>
      ⟨D x y / β, by
        by_cases h : D x y = 0
        · rw [h, zero_div]
          exact Set.mem_insert _ _
        · have := hD x y x0 x0 h (by rw [hDx0]; exact hβc)
          rw [hDx0] at this
          exact Set.mem_insert_of_mem _ this⟩
    refine ⟨(s, E), Set.mem_univ _, ?_⟩
    have hE : (∑ x, ∑ y, D x y / (β : ℂ)) = (∑ x, ∑ y, D x y) / β := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_div]
    simp only [E]
    rw [hE, Complex.div_ofReal_re, hsumB, div_div]
  · simp only [not_exists, not_not] at hd
    have hD0 := hzero hd
    have h0 : (∑ x, ∑ y, D x y) = 0 := by simp [hD0]
    rw [h0, Complex.zero_re, zero_div]
    refine ⟨(∅, fun _ _ => ⟨0, Set.mem_insert _ _⟩), Set.mem_univ _, ?_⟩
    simp

end FactorSet

section Arrays

variable {Ω : Type} [Fintype Ω] {P : Type u} [Fintype P]

/-- The norm matrix `nm_h(x, y) = ∑_c |h(x, y, c)|²` of an array (Section 26). -/
def arrayNormMat (h : Ω → Ω → P → ℂ) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y => ∑ c, Complex.normSq (h x y c)

/-- The Gram matrix of the closing, `gm_h(x, x') = ∑_c h(x, x, c) conj h(x', x', c)`
(Section 26). -/
def arrayGramMat (h : Ω → Ω → P → ℂ) : Matrix Ω Ω ℂ :=
  Matrix.of fun x x' => ∑ c, h x x c * conj (h x' x' c)

/-- The matrix `gm_h ∘ conj gm_h`, as a real matrix. -/
def arrayGramSchur (h : Ω → Ω → P → ℂ) : Matrix Ω Ω ℝ :=
  Matrix.of fun x x' => Complex.normSq (arrayGramMat h x x')

/-- The closing of the first two indices, `c ↦ ∑ₓ h(x, x, c)`. -/
def arrayClose (h : Ω → Ω → P → ℂ) : P → ℂ := fun c => ∑ x, h x x c

/-- The closing ratio `cr(h) = ‖closing of h‖² / ‖h‖²` (Section 26). -/
def arrayClosingRatio (h : Ω → Ω → P → ℂ) : ℝ :=
  (∑ c, Complex.normSq (arrayClose h c)) / ∑ x, ∑ y, ∑ c, Complex.normSq (h x y c)

/-- The entries of the Gram matrix sum to the squared norm of the closing. -/
theorem sum_arrayGramMat (h : Ω → Ω → P → ℂ) :
    ∑ x, ∑ x', arrayGramMat h x x' = ((∑ c, Complex.normSq (arrayClose h c) : ℝ) : ℂ) := by
  simp only [arrayGramMat, arrayClose, Matrix.of_apply, Complex.ofReal_sum, ← Complex.mul_conj,
    map_sum, Finset.sum_mul_sum]
  have hx : ∀ x : Ω, (∑ x' : Ω, ∑ c : P, h x x c * conj (h x' x' c)) =
      ∑ c : P, ∑ x' : Ω, h x x c * conj (h x' x' c) := fun x => Finset.sum_comm
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]

/-- The entries of the norm matrix sum to the squared norm of the array. -/
theorem sum_arrayNormMat (h : Ω → Ω → P → ℂ) :
    ∑ x, ∑ y, arrayNormMat h x y = ∑ x, ∑ y, ∑ c, Complex.normSq (h x y c) := by
  simp only [arrayNormMat, Matrix.of_apply]

variable [DecidableEq Ω]

/-- Lemma 26.4 at one array `h(x, y, c)`, `c` in an arbitrary finite set `P`, with the set of
closing ratios `factorSet Ω (complexRoots ι)`. -/
theorem arrayClosingRatio_mem_factorSet_or_pump {K : Type} [Field K] (ι : K →+* ℂ)
    (h : Ω → Ω → P → ℂ)
    (rows : HasTorsionRatios fun x => ((∑ y, arrayNormMat h x y : ℝ) : ℂ))
    (cols : HasTorsionRatios fun y => ((∑ x, arrayNormMat h x y : ℝ) : ℂ))
    (sqRows : HasTorsionRatios fun x => ((∑ y, arrayNormMat h x y ^ 2 : ℝ) : ℂ))
    (powers : ∀ k, 1 ≤ k → k ≤ Fintype.card Ω →
      HasTorsionRatios fun x => ∑ y, arrayGramMat h x y ^ k)
    (hK : ∃ c : ℂ, ∃ t : Matrix Ω Ω K, arrayGramMat h = c • t.map ι) :
    IsPump (arrayNormMat h * (arrayNormMat h)ᵀ) ∨ IsPump (arrayGramSchur h) ∨
      arrayClosingRatio h ∈ factorSet Ω (complexRoots ι) := by
  by_cases hB : IsPump (arrayNormMat h * (arrayNormMat h)ᵀ)
  · exact Or.inl hB
  by_cases hD : IsPump (arrayGramSchur h)
  · exact Or.inr (Or.inl hD)
  refine Or.inr (Or.inr ?_)
  have nn : ∀ x y, 0 ≤ arrayNormMat h x y := fun x y =>
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _
  obtain ⟨β, hβ, hunif⟩ := exists_uniform_of_noPump (arrayNormMat h) nn
    (hasTorsionRatios_real_of_complex _ rows) (hasTorsionRatios_real_of_complex _ cols)
    (hasTorsionRatios_real_of_complex _ sqRows) hB
  let v : Ω → P → ℂ := fun x c => h x x c
  have hG : arrayGramMat h = gram v := by
    ext x y
    simp only [arrayGramMat, gram, cdot, Matrix.of_apply, v]
  have hS : arrayGramSchur h = schur v := by
    ext x y
    simp only [arrayGramSchur, schur, Matrix.of_apply, hG]
  have hdiagv : ∀ x, sqNorm (v x) = arrayNormMat h x x := fun x => by
    simp only [sqNorm, arrayNormMat, Matrix.of_apply, v]
  have htor : ∀ x y x' y', arrayGramMat h x y ≠ 0 → arrayGramMat h x' y' ≠ 0 →
      IsOfFinOrder (arrayGramMat h x y / arrayGramMat h x' y') := by
    intro x y x' y' h1 h2
    rw [hG] at h1 h2 ⊢
    exact gram_ratio_isOfFinOrder_of_noPump v β hβ (fun z => by rw [hdiagv]; exact hunif z z)
      (by rw [← hS]; exact hD) (fun k hk hkq => by rw [← hG]; exact powers k hk hkq) h1 h2
  obtain ⟨c, t, ht⟩ := hK
  have hR : RatiosIn (complexRoots ι) (arrayGramMat h) :=
    ratiosIn_complexRoots_of_torsion ι Set.univ _ ⟨t, Set.mem_univ _, c, ht⟩ htor
  have hratio : arrayClosingRatio h =
      (∑ x, ∑ y, arrayGramMat h x y).re / ∑ x, ∑ y, arrayNormMat h x y := by
    rw [sum_arrayGramMat, Complex.ofReal_re, sum_arrayNormMat]
    rfl
  rw [hratio]
  apply ratio_mem_factorSet_of_uniform _ _ _ β hβ hunif
  · intro x
    simp only [arrayGramMat, arrayNormMat, Matrix.of_apply, Complex.mul_conj, Complex.ofReal_sum]
  · intro hz
    have h0 : ∀ x c, h x x c = 0 := by
      intro x c
      have hx := hz x
      simp only [arrayNormMat, Matrix.of_apply] at hx
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        Complex.normSq_nonneg _).mp hx c (Finset.mem_univ _))
    ext x y
    simp [arrayGramMat, h0]
  · exact hR

end Arrays

/-- **Lemma 26.4 (the two closings of an array)**, as printed. Let `K` be a number field,
embedded in `ℂ` by `ι`, with `τ` roots of unity, and let `q` be a number. There is a set `S` of
at most `2^{q²} (1 + τ)^{q²}` numbers, depending on `q` and `K` only, with the following
property. Let `Ω` be a set of `q` elements and let `h ≠ 0` be an array of complex numbers
`h(x, y, c)`, with `x, y ∈ Ω` and `c` in a further finite set `P`, such that the following
vectors indexed by `Ω` are torsion: the row sums and the column sums of the norm matrix `nm_h`,
the row sums of its entrywise square, and the row sums of the entrywise powers `gm_h^{∘k}` of
the Gram matrix for `1 ≤ k ≤ q`; and such that `gm_h` is a complex multiple of a matrix with
entries in `K`. Then one of the matrices `nm_h nm_hᵀ` and `gm_h ∘ conj gm_h` is real with
nonnegative entries and positive semidefinite with two distinct positive eigenvalues
(`IsPump`), or the closing ratio `cr(h)` belongs to `S`. -/
theorem capFactor_mem_factorSet_or_pump_full {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (q : ℕ) :
    ∃ S : Set ℝ, S.Finite ∧
      S.ncard ≤ 2 ^ (q ^ 2) *
        (1 + ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard) ^ (q ^ 2) ∧
      ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω], Fintype.card Ω = q →
      ∀ (P : Type u) [Fintype P] (h : Ω → Ω → P → ℂ), h ≠ 0 →
        HasTorsionRatios (fun x => ((∑ y, arrayNormMat h x y : ℝ) : ℂ)) →
        HasTorsionRatios (fun y => ((∑ x, arrayNormMat h x y : ℝ) : ℂ)) →
        HasTorsionRatios (fun x => ((∑ y, arrayNormMat h x y ^ 2 : ℝ) : ℂ)) →
        (∀ k, 1 ≤ k → k ≤ q → HasTorsionRatios fun x => ∑ y, arrayGramMat h x y ^ k) →
        (∃ c : ℂ, ∃ t : Matrix Ω Ω K, arrayGramMat h = c • t.map ι) →
        IsPump (arrayNormMat h * (arrayNormMat h)ᵀ) ∨ IsPump (arrayGramSchur h) ∨
          arrayClosingRatio h ∈ S := by
  have hRts := SymPlGH.Problem.finite_roots_of_unity_in_number_field K
  have hU : (complexRoots ι).Finite := hRts.image ι
  have hcard : (complexRoots ι).ncard ≤
      ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard := Set.ncard_image_le hRts
  obtain ⟨fin, bound⟩ := factorSet_finite (C := Fin q) (complexRoots ι) hU
  rw [Fintype.card_fin] at bound
  refine ⟨factorSet (Fin q) (complexRoots ι), fin,
    bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), ?_⟩
  intro Ω _ _ hq P _ h _ rows cols sqRows powers hK
  rw [← factorSet_equiv (Fintype.equivFinOfCardEq hq)]
  exact arrayClosingRatio_mem_factorSet_or_pump ι h rows cols sqRows
    (fun k hk hkq => powers k hk (hkq.trans_eq hq)) hK

/-- **Lemma 26.4 (the two closings of an array).** The printed statement: `capFactor_mem_factorSet_or_pump_full`. -/
alias capFactor_mem_factorSet_or_pump := capFactor_mem_factorSet_or_pump_full

end SymPlGH.FiniteType
