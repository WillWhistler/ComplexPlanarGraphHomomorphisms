module

public import SymPlGH.Structure.Primary.Join
public import SymPlGH.Problem.PoweredHadamardBlowupFibres
public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeClasses

/-!
# Array facts for the primary split of Powers

Theorem 9.2, the steps between the powered charts and
the joining lemma `join_closed`:

* `closedRows_of_gaugedCharacters`: a dephased table that is a gauged
  character table (the conclusion of the odd prime-power reading)
  has rows closed under entrywise products;
* `card_image_congr`, `card_rows_eq_order`: the number of distinct rows of a
  table dephased in one column is the order of a Hadamard blow-up chart;
* `rowFibre_card`: the rows of a chart with a transposed chart have
  classes of one size;
* `fibre_card_of_counts`: equal class sizes upstairs and downstairs give
  equal fibres of the power map on distinct rows;
* `exists_primaryExponents`: one exponent per prime of an odd modulus with the
  reconstruction property.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Primary

open SymPlGH.TwoSorted
open scoped Classical BigOperators

/-- A dephased gauged character table has rows closed under products
(Lemma 9.6, applied through the dephasing). -/
theorem closedRows_of_gaugedCharacters {q : ℕ} {Γ : Type*} [CommGroup Γ]
    (N : Fin q → Fin q → ℂ) (g : Fin q → Γ) (onto : Function.Surjective g)
    (χ : Fin q → (Γ →* ℂˣ)) (l r : Fin q → ℂˣ)
    (read : ∀ i j, N i j = (l i : ℂ) * (χ j (g i) : ℂ) * (r j : ℂ))
    (i₀ j₀ : Fin q) (firstRow : ∀ j, N i₀ j = 1) (firstColumn : ∀ i, N i j₀ = 1) :
    ∀ i i', ∃ i'', ∀ j, N i'' j = N i j * N i' j := by
  -- the normal form in units
  have unitRead (i j : Fin q) :
      N i j = ((χ j (g i * (g i₀)⁻¹) * (χ j₀ (g i * (g i₀)⁻¹))⁻¹ : ℂˣ) : ℂ) := by
    have rj : (r j : ℂ) = ((l i₀ : ℂ) * (χ j (g i₀) : ℂ))⁻¹ := by
      have h := firstRow j
      rw [read] at h
      exact eq_inv_of_mul_eq_one_right h
    have li : (l i : ℂ) = ((χ j₀ (g i) : ℂ) * (r j₀ : ℂ))⁻¹ := by
      have h := firstColumn i
      rw [read] at h
      exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h)
    have base : (l i₀ : ℂ) * (χ j₀ (g i₀) : ℂ) * (r j₀ : ℂ) = 1 := by
      rw [← read]; exact firstRow j₀
    have rj₀ : (r j₀ : ℂ) = ((l i₀ : ℂ) * (χ j₀ (g i₀) : ℂ))⁻¹ := by
      exact eq_inv_of_mul_eq_one_right base
    rw [read, li, rj, rj₀]
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have := (l i₀).ne_zero
    have := (χ j (g i₀)).ne_zero
    have := (χ j₀ (g i₀)).ne_zero
    have := (χ j₀ (g i)).ne_zero
    have := (χ j (g i)).ne_zero
    field_simp
  intro i i'
  obtain ⟨i'', hi''⟩ := onto (g i * g i' * (g i₀)⁻¹)
  refine ⟨i'', fun j => ?_⟩
  rw [unitRead, unitRead, unitRead, hi'']
  have : g i * g i' * (g i₀)⁻¹ * (g i₀)⁻¹ = (g i * (g i₀)⁻¹) * (g i' * (g i₀)⁻¹) := by
    rw [mul_mul_mul_comm, mul_assoc (g i) (g i') (g i₀)⁻¹]
    group
  rw [this]
  simp only [map_mul, mul_inv, Units.val_mul]
  ring

/-- Two maps with the same equality relation have images of one size. -/
theorem card_image_congr {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (f : ι → α) (g : ι → β) (same : ∀ i i', f i = f i' ↔ g i = g i') :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  apply Finset.card_bij (fun y hy => g (Finset.mem_image.mp hy).choose)
  · intro y hy
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy y' hy' eq
    have a := (Finset.mem_image.mp hy).choose_spec.2
    have b := (Finset.mem_image.mp hy').choose_spec.2
    rw [← a, ← b]
    exact (same _ _).mpr eq
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact (same _ _).mp (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i))).choose_spec.2

/-- A surjection onto `Fin k` has an image of size `k`. -/
theorem card_image_of_surjective {ι : Type*} [Fintype ι] {k : ℕ} (f : ι → Fin k)
    (onto : Function.Surjective f) : (Finset.univ.image f).card = k := by
  rw [Finset.image_univ_of_surjective onto, Finset.card_univ, Fintype.card_fin]

/-- In a table dephased in one column, proportional rows are equal. -/
theorem rectRowProportional_iff_eq {q r : ℕ} {K : Type*} [Field K] (N : Fin q → Fin r → K)
    (j₀ : Fin r) (firstColumn : ∀ i, N i j₀ = 1) (i i' : Fin q) :
    RectRowProportional N i i' ↔ (fun j => N i j) = (fun j => N i' j) := by
  constructor
  · rintro ⟨s, _, h⟩
    have s1 : s = 1 := by simpa [firstColumn] using (h j₀).symm
    funext j
    rw [h j, s1, one_mul]
  · intro h
    exact ⟨1, one_ne_zero, fun j => by rw [one_mul]; exact congrFun h j⟩

/-- The distinct rows of a column-dephased table are counted by a chart. -/
theorem card_rows_eq_order {q : ℕ} {N : Fin q → Fin q → ℂ} (B : HadamardBlowup N)
    (onto : Function.Surjective B.rowClass) (j₀ : Fin q) (firstColumn : ∀ i, N i j₀ = 1) :
    (Finset.univ.image fun i => fun j => N i j).card = B.order := by
  rw [card_image_congr (fun i => fun j => N i j) B.rowClass fun i i' => by
    rw [B.rowClass_eq_iff_proportional, rectRowProportional_iff_eq N j₀ firstColumn],
    card_image_of_surjective _ onto]

/-- The classes of equal rows of a column-dephased chart all have one size. -/
theorem rowFibre_card {q : ℕ} {N : Fin q → Fin q → ℂ} (B : HadamardBlowup N)
    (C : HadamardBlowup fun i j => N j i) (onto : Function.Surjective B.rowClass)
    (transposeOnto : Function.Surjective C.rowClass) (j₀ : Fin q) (firstColumn : ∀ i, N i j₀ = 1)
    (u : Fin q) :
    (Finset.univ.filter fun i => (fun j => N i j) = (fun j => N u j)).card = C.columnMultiplicity := by
  have card := B.rowCard_eq_transposeColumnMultiplicity C onto transposeOnto (B.rowClass u)
  rw [← card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    rw [Finset.mem_filter, B.rowClass_eq_iff_proportional, rectRowProportional_iff_eq N j₀ firstColumn]
    simp

/-- Equal class sizes of two row maps give equal fibres of the induced map on
distinct rows (Lemma 9.6). -/
theorem fibre_card_of_counts {ι α : Type*} [Fintype ι] [DecidableEq α] [Monoid α]
    (φ : ι → α) (k : ℕ) (c₁ c₂ : ℕ) (c₁pos : 0 < c₁)
    (upstairs : ∀ u, (Finset.univ.filter fun i => φ i = φ u).card = c₁)
    (downstairs : ∀ u, (Finset.univ.filter fun i => φ i ^ k = φ u ^ k).card = c₂) :
    ∀ y ∈ (Finset.univ.image φ).image (fun x => x ^ k),
      ((Finset.univ.image φ).filter fun x => x ^ k = y).card = c₂ / c₁ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  have split : (Finset.univ.filter fun i => φ i ^ k = φ u ^ k).card =
      ((Finset.univ.image φ).filter fun x => x ^ k = φ u ^ k).card * c₁ := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := (Finset.univ.image φ).filter fun x => x ^ k = φ u ^ k)]
    · rw [Finset.sum_congr rfl, Finset.sum_const, smul_eq_mul]
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      rw [← upstairs v]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      rw [h]
      exact (Finset.mem_filter.mp hx).2
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (Finset.mem_filter.mp hi).2⟩
  rw [downstairs u] at split
  rw [split, Nat.mul_div_cancel _ c₁pos]

/-- One exponent per prime of `m` with the reconstruction property: every
element of exponent dividing `m` is the product of its powers, and each
exponent is a multiple of `m / p ^ v` (Lemma 9.3). -/
theorem exists_primaryExponents (m : ℕ) (mPos : 0 < m) :
    ∃ f : ℕ → ℕ, (∀ p ∈ m.primeFactors, m / p ^ m.factorization p ∣ f p) ∧
      ∀ {M : Type*} [CommMonoid M] (x : M), x ^ m = 1 → x = ∏ p ∈ m.primeFactors, x ^ f p := by
  let v (p : ℕ) := m.factorization p
  have coprime (p : ℕ) (hp : p ∈ m.primeFactors) : Nat.Coprime (p ^ v p) (m / p ^ v p) :=
    Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) mPos.ne' |>.symm |> fun h => by
      simpa [v] using (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero (by
        exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd mPos.ne'
          (Nat.dvd_of_mem_primeFactors hp) |>.ne')) _ _).mpr h.symm
  let f (p : ℕ) : ℕ := if hp : p ∈ m.primeFactors then
    (Nat.chineseRemainder (coprime p hp) 1 0).val else 0
  have fOne (p : ℕ) (hp : p ∈ m.primeFactors) : f p ≡ 1 [MOD p ^ v p] := by
    simp only [f, hp, ↓reduceDIte]; exact (Nat.chineseRemainder (coprime p hp) 1 0).property.1
  have fZero (p : ℕ) (hp : p ∈ m.primeFactors) : f p ≡ 0 [MOD m / p ^ v p] := by
    simp only [f, hp, ↓reduceDIte]; exact (Nat.chineseRemainder (coprime p hp) 1 0).property.2
  refine ⟨f, fun p hp => Nat.modEq_zero_iff_dvd.mp (fZero p hp), ?_⟩
  intro M _ x root
  rw [Finset.prod_pow_eq_pow_sum]
  -- the sum is one modulo every prime power of `m`, hence modulo `m`
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : (∑ p' ∈ m.primeFactors, f p') ≡ 1 [MOD p ^ v p] := by
    rw [← Finset.add_sum_erase _ _ hp]
    have rest : (∑ p' ∈ m.primeFactors.erase p, f p') ≡ 0 [MOD p ^ v p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      apply Finset.dvd_sum
      intro p' hp'
      have ne : p' ≠ p := Finset.ne_of_mem_erase hp'
      have hp'm := Finset.mem_of_mem_erase hp'
      refine (Nat.dvd_div_of_mul_dvd ?_).trans (Nat.modEq_zero_iff_dvd.mp (fZero p' hp'm))
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp'm)
          (Nat.prime_of_mem_primeFactors hp)).mpr ne))
        (Nat.ordProj_dvd m p') (Nat.ordProj_dvd m p))
    simpa using (fOne p hp).add rest
  by_cases one : m = 1
  · subst one; simpa using root
  have sumPos : 1 ≤ ∑ p' ∈ m.primeFactors, f p' := by
    obtain ⟨p, hp⟩ : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    by_contra zero
    have : (∑ p' ∈ m.primeFactors, f p') = 0 := by omega
    have e := each p hp
    rw [this] at e
    have big : 1 < p ^ v p := Nat.one_lt_pow
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd mPos.ne'
        (Nat.dvd_of_mem_primeFactors hp)).ne' (Nat.prime_of_mem_primeFactors hp).one_lt
    have := Nat.ModEq.symm e
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr big.ne', Nat.zero_mod] at this
    exact one_ne_zero this
  have dvd : m ∣ (∑ p' ∈ m.primeFactors, f p') - 1 := by
    have prod := prod_dvd_of_primePowers m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p => p ^ v p) (fun p _ => ⟨v p, rfl⟩) _
      (fun p hp => (Nat.modEq_iff_dvd' sumPos).mp (each p hp).symm)
    rwa [← Nat.prod_primeFactors_pow_factorization mPos.ne'] at prod
  obtain ⟨k, hk⟩ := dvd
  have : (∑ p' ∈ m.primeFactors, f p') = m * k + 1 := by omega
  rw [this, pow_succ, pow_mul, root, one_pow, one_mul]

end SymPlGH.Structure.Primary
