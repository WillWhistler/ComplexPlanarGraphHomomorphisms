module

public import SymPlGH.FiniteType.PumpArrays

/-!
# A pump from one nonflat table, on arrays

The array part of the pump extraction of Section 26. For a complex table `A` put
`X_k = A^{∘k}`, its row Gram `G_k = X_k X_k^*` (`gram`) and
`P_k = G_k ∘ Ḡ_k` (`schur`). The rows of `A` are constant on the fibres
of a map `clX` and its columns on the fibres of a map `clY` (the twin
classes of the physical colours); the bound `q` of the text is the
number of classes, the cardinality of the target of `clY`.

* `exists_powerSum_ne_zero_of_twin`: the Vandermonde step of A2d S4.6
  for an array constant on the fibres of a map to `κ`, with the bound
  `card κ`: the array takes at most `card κ` distinct values.
* `gram_div_isOfFinOrder_of_noPump_of_twin`: the `D` half of S4.6 for a
  family whose rows are constant on the fibres of a map to `κ`, from the
  row sums of `G^{∘r}` for `r ≤ card κ`.
* `isOfFinOrder_column_of_noPump`: if no `P_k` with `1 ≤ k ≤ q` is a pump and the squared row norms
  of the `X_k` and the row sums of the `G_k^{∘r}` have torsion ratios, then two nonzero entries of
  one column of `A` have a torsion ratio (third paragraph of the proof in Section 26).
* `hasTorsionRatios_of_columns_exp`: an exponent `e` making the nonzero
  entries of every column of `A^{∘e}` equal, and torsion ratios of the
  column sums of `A^{∘e}` and `A^{∘2e}`, give torsion ratios of all
  nonzero entries of `A` (last paragraph of the proof).
* `pump_of_nonflat`: one of the first `card Y` powers gives a pump, from the squared row norms, the
  row sums of `G_k^{∘r}` for `r ≤ card X` and the column sums of all positive powers;
  `exists_isPump_of_nonflat_twin`: the same with the class bounds; `exists_isPump_of_nonflat_exp`:
  the column sums at `e` and `2e` only, for an exponent `e` killing the torsion ratios within the
  columns; `nonflat_unary_or_isPump`: the finite alternative of Section 26.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

section Vandermonde

open Polynomial in
/-- **Vandermonde step of S4.6 over classes.** A complex array with a
nonzero entry, constant on the fibres of `cl : ι → κ`, has a nonzero
power sum `∑ f^k` for some `1 ≤ k ≤ card κ`. The polynomial
`X ∏ (X - z)` over the other nonzero values vanishes at every value but
one, has no constant term and degree at most the number of values. -/
theorem exists_powerSum_ne_zero_of_twin {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℂ)
    (cl : ι → κ) (twin : ∀ i i', cl i = cl i' → f i = f i') (hf : ∃ i, f i ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card κ ∧ ∑ i, f i ^ k ≠ 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hf
  let g : κ → ℂ := fun c => if h : ∃ i, cl i = c then f h.choose else 0
  have hg : ∀ i, f i = g (cl i) := by
    intro i
    have h : ∃ i', cl i' = cl i := ⟨i, rfl⟩
    simp only [g]
    rw [dite_eq_left h]
    exact (twin _ _ h.choose_spec).symm
  let Z : Finset ℂ := (Finset.univ.image f).erase 0
  let z1 : ℂ := f i0
  have hz1Z : z1 ∈ Z := Finset.mem_erase.mpr ⟨hi0, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let p : ℂ[X] := X * ∏ z ∈ Z.erase z1, (X - C z)
  have hdeg : p.natDegree < Fintype.card κ + 1 := by
    have h1 : p.natDegree ≤ 1 + (Z.erase z1).card := by
      refine natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le ?_)
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc ∑ z ∈ Z.erase z1, (X - C z).natDegree ≤ ∑ _z ∈ Z.erase z1, 1 :=
            Finset.sum_le_sum (f := fun z => (X - C z : ℂ[X]).natDegree) fun z _ =>
              natDegree_X_sub_C_le z
        _ = (Z.erase z1).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (Z.erase z1).card + 1 = Z.card := Finset.card_erase_add_one hz1Z
    have h3 : Z.card ≤ Fintype.card κ := by
      calc Z.card ≤ (Finset.univ.image f).card := Finset.card_erase_le
        _ ≤ (Finset.univ.image g).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨cl i, Finset.mem_univ _, (hg i).symm⟩
        _ ≤ Fintype.card κ := Finset.card_image_le.trans (le_of_eq Finset.card_univ)
    omega
  by_contra hall
  push Not at hall
  have hsum0 : ∑ i, p.eval (f i) = 0 := by
    simp only [eval_eq_sum_range' hdeg]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, coeff_X_mul_zero, zero_mul]
    · rw [hall k hpos (by have := Finset.mem_range.mp hk; omega), mul_zero]
  have hval : ∀ i, p.eval (f i) = if f i = z1 then p.eval z1 else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      by_cases h0 : f i = 0
      · rw [h0, zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (i := f i)
        · exact Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr
            ⟨h0, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩⟩
        · exact sub_self _
  have hz1 : p.eval z1 ≠ 0 := by
    simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    refine mul_ne_zero hi0 (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
  rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const] at hsum0
  have hcard : (Finset.univ.filter fun i => f i = z1).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [nsmul_eq_mul] at hsum0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard) hz1 hsum0

end Vandermonde

section DHalf

variable {C : Type*} [Fintype C] [DecidableEq C] {ι : Type*} [Fintype ι]

/-- **The `D` half of S4.6 over classes.** Let the rows of the family `v`
be constant on the fibres of `cl : C → κ`, let the positive diagonal
entries of the Gram matrix `D` share the value `β`, let `D ∘ D̄` be no
pump, and let the row sums of `D^{∘k}` have torsion ratios for
`1 ≤ k ≤ card κ`. Then every nonzero entry of `D` is `β` times a root of
unity. At `cl = id` this is `gram_div_isOfFinOrder_of_noPump`. -/
theorem gram_div_isOfFinOrder_of_noPump_of_twin (v : C → ι → ℂ) (β : ℝ) (hβ : 0 < β)
    (diag : ∀ x, sqNorm (v x) = 0 ∨ sqNorm (v x) = β)
    (noPump : ¬ IsPump (schur v)) {κ : Type*} [Fintype κ] (cl : C → κ)
    (twin : ∀ z z', cl z = cl z' → v z = v z')
    (powers : ∀ k, 0 < k → k ≤ Fintype.card κ →
      HasTorsionRatios (fun x => ∑ y, gram v x y ^ k))
    {x y : C} (hxy : gram v x y ≠ 0) :
    IsOfFinOrder (gram v x y / β) := by
  classical
  let P := schur v
  have nn : ∀ i j, 0 ≤ P i j := fun i j => Complex.normSq_nonneg _
  have symmetric : ∀ i j, P i j = P j i := by
    intro i j
    simp only [P, schur, Matrix.of_apply, gram_swap v i j, Complex.normSq_conj]
  obtain ⟨s, hs⟩ := exists_sq_eq_smul_of_not_isPump P nn (schur_posSemidef v) noPump
  have hsq : ∀ i k, (∑ j, P i j * P j k) = s * P i k := by
    intro i k
    have := congrArg (fun H : Matrix C C ℝ => H i k) hs
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using this
  have dead : ∀ i, sqNorm (v i) = 0 → ∀ k, P i k = 0 := by
    intro i hi k
    simp only [P, schur, Matrix.of_apply, gram_eq_zero_of_dead v hi, map_zero]
  have liveDiag : ∀ i, sqNorm (v i) = β → P i i = β ^ 2 := by
    intro i hi
    simp only [P, schur, Matrix.of_apply, gram_self, hi, Complex.normSq_ofReal, pow_two]
  have bound : ∀ i j, P i j ≤ β ^ 2 := by
    intro i j
    have h := normSq_cdot_le (v i) (v j)
    have hi : sqNorm (v i) ≤ β := by rcases diag i with h | h <;> linarith [h ▸ hβ.le]
    have hj : sqNorm (v j) ≤ β := by rcases diag j with h | h <;> linarith [h ▸ hβ.le]
    calc P i j = Complex.normSq (cdot (v i) (v j)) := rfl
      _ ≤ sqNorm (v i) * sqNorm (v j) := h
      _ ≤ β * β := mul_le_mul hi hj (sqNorm_nonneg _) hβ.le
      _ = β ^ 2 := (pow_two β).symm
  have hxlive : sqNorm (v x) = β := by
    rcases diag x with h | h
    · exact absurd (gram_eq_zero_of_dead v h y) hxy
    · exact h
  have hylive : sqNorm (v y) = β := by
    rcases diag y with h | h
    · exact absurd (by rw [gram_swap, gram_eq_zero_of_dead v h x, map_zero]) hxy
    · exact h
  have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
  have rowSq : ∀ i, sqNorm (v i) = β → s * β ^ 2 = ∑ k, P i k * P i k := by
    intro i hi
    rw [← liveDiag i hi, ← hsq i i]
    exact Finset.sum_congr rfl fun k _ => by rw [symmetric k i]
  have spos : 0 < s := by
    have h := rowSq x hxlive
    have hle : P x x * P x x ≤ ∑ k, P x k * P x k :=
      Finset.single_le_sum (f := fun k => P x k * P x k)
        (fun k _ => mul_nonneg (nn x k) (nn x k)) (Finset.mem_univ x)
    rw [liveDiag x hxlive] at hle
    nlinarith
  let r : C → ℝ := fun i => ∑ k, P i k
  have rnn : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun k _ => nn i k
  have rge : ∀ i, sqNorm (v i) = β → s ≤ r i := by
    intro i hi
    have h := rowSq i hi
    have hle : ∑ k, P i k * P i k ≤ ∑ k, β ^ 2 * P i k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (bound i k) (nn i k)
    rw [← Finset.mul_sum, ← h] at hle
    change s ≤ ∑ k, P i k
    nlinarith
  have total : ∑ i, r i * (r i - s) = 0 := by
    have h1 : ∑ i, r i * r i = ∑ j, ∑ k, ∑ i, P j i * P i k := by
      simp only [r, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        rw [symmetric i j]
    have h2 : ∑ j, ∑ k, ∑ i, P j i * P i k = s * ∑ i, r i := by
      simp only [hsq, r, Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    rw [Finset.mul_sum]
    simp only [mul_comm s, sub_self]
  have rowMass : ∀ i, r i = 0 ∨ r i = s := by
    intro i
    have hterm : ∀ j, 0 ≤ r j * (r j - s) := by
      intro j
      rcases diag j with h | h
      · have : r j = 0 := Finset.sum_eq_zero fun k _ => dead j h k
        rw [this, zero_mul]
      · exact mul_nonneg (rnn j) (sub_nonneg.mpr (rge j h))
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp total i
      (Finset.mem_univ i)
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have diagonal : ∀ i, r i ≠ 0 → P i i = β ^ 2 := by
    intro i hi
    rcases diag i with h | h
    · exact absurd (Finset.sum_eq_zero fun k _ => dead i h k) hi
    · exact liveDiag i h
  have range := zero_or_active_diagonal_of_scaled_idempotent P nn symmetric s (β ^ 2) s spos
    rowMass diagonal bound hs
  have hPxy : P x y = β ^ 2 := by
    rcases range x y with h | h
    · exact absurd (Complex.normSq_eq_zero.mp h) hxy
    · exact h
  let u : ℂ := gram v x y / β
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hu : u ≠ 0 := div_ne_zero hxy hβc
  have prop : ∀ p, v x p = u * v y p := by
    have h := eq_smul_of_normSq_cdot_eq (v x) (v y) (by rw [hylive]; exact hβ.ne')
      (by
        change P x y = _
        rw [hPxy, hxlive, hylive, pow_two])
    intro p
    rw [h p, hylive]
    rfl
  have row : ∀ z, gram v x z = u * gram v y z := by
    intro z
    simp only [gram, cdot, Matrix.of_apply, prop, Finset.mul_sum, mul_assoc]
  obtain ⟨k, hk, hkq, hne⟩ := exists_powerSum_ne_zero_of_twin (fun z => gram v y z) cl
    (fun z z' h => by
      simp only [gram, Matrix.of_apply]
      rw [twin z z' h])
    ⟨y, by rw [gram_self, hylive]; exact hβc⟩
  have hrowk : (∑ z, gram v x z ^ k) = u ^ k * ∑ z, gram v y z ^ k := by
    simp only [row, mul_pow, Finset.mul_sum]
  have hxne : (∑ z, gram v x z ^ k) ≠ 0 := by
    rw [hrowk]
    exact mul_ne_zero (pow_ne_zero _ hu) hne
  have htor := powers k hk hkq x y hxne hne
  dsimp only at htor
  rw [hrowk, mul_div_assoc, div_self hne, mul_one] at htor
  exact htor.of_pow hk.ne'

end DHalf

section Extract

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- **The Vandermonde step of Section 26.** If `A x y` and `A z y` are nonzero, one of the first
`card κ` power sums of the list `(A x j Ā z j)_j` is nonzero; it is the entry `(x, z)` of the power
Gram `G_k`. -/
theorem exists_gram_pow_ne_zero (A : X → Y → ℂ) {κ : Type*} [Fintype κ] (cl : Y → κ)
    (twin : ∀ x y y', cl y = cl y' → A x y = A x y') {x z : X} {y : Y}
    (hx : A x y ≠ 0) (hz : A z y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κ ∧ gram (fun i j => A i j ^ k) x z ≠ 0 := by
  obtain ⟨k, hk, bound, h⟩ := exists_powerSum_ne_zero_of_twin (fun j => A x j * conj (A z j)) cl
    (fun j j' h => by simp only [twin x j j' h, twin z j j' h])
    ⟨y, mul_ne_zero hx (by simpa using hz)⟩
  refine ⟨k, hk, bound, ?_⟩
  simpa only [gram, Matrix.of_apply, cdot, mul_pow, map_pow] using h

/-- **Equality in Cauchy–Schwarz at a nonzero Gram entry** (Section 26): if the squared row norms
of `v` and the row sums of `G^{∘r}`, `r ≤ card κ`, have torsion ratios, the rows of `v` are constant
on the fibres of a map to `κ` and `G ∘ Ḡ` is no pump, then a nonzero entry `G(x, z)` makes row `x` a
root of unity times row `z`. -/
theorem isOfFinOrder_div_of_gram (v : X → Y → ℂ) {κ : Type*} [Fintype κ] (cl : X → κ)
    (twin : ∀ i i', cl i = cl i' → v i = v i')
    (mass : HasTorsionRatios (fun i => (sqNorm (v i) : ℂ)))
    (rows : ∀ r : ℕ, 0 < r → r ≤ Fintype.card κ →
      HasTorsionRatios (fun i => ∑ j, gram v i j ^ r))
    (noPump : ¬ IsPump (schur v)) {x z : X} {y : Y}
    (hx : v x y ≠ 0) (hz : v z y ≠ 0) (h : gram v x z ≠ 0) :
    IsOfFinOrder (v x y / v z y) := by
  obtain ⟨b, hb, diag⟩ := exists_positive_mass_of_torsionRatios (fun i => sqNorm (v i))
    (fun _ => sqNorm_nonneg _) (hasTorsionRatios_real_of_complex _ mass)
  have live (i : X) (hi : v i y ≠ 0) : sqNorm (v i) = b :=
    (diag i).resolve_left fun dead => hi (congrFun ((sqNorm_eq_zero_iff _).mp dead) y)
  have tor := gram_div_isOfFinOrder_of_noPump_of_twin v b hb diag noPump cl twin rows h
  have mod1 : Complex.normSq (gram v x z / (b : ℂ)) = 1 := by
    obtain ⟨n, hn, he⟩ := tor.exists_pow_eq_one
    apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn.ne').mp
    rw [← map_pow, he, map_one]
  rw [map_div₀, Complex.normSq_ofReal] at mod1
  have eq : Complex.normSq (cdot (v x) (v z)) = sqNorm (v x) * sqNorm (v z) := by
    rw [live x hx, live z hz]
    exact (div_eq_one_iff_eq (mul_ne_zero hb.ne' hb.ne')).mp mod1
  have prop := eq_smul_of_normSq_cdot_eq (v x) (v z) (by rw [live z hz]; exact hb.ne') eq y
  rw [live z hz] at prop
  rw [prop, mul_div_cancel_right₀ _ hz]
  exact tor

/-- **The within-column step of Section 26.** Let the rows and columns of `A` be constant on the
fibres of `clX` and `clY`. If no `P_k` with `1 ≤ k ≤ card κY` is a pump, and the squared row norms
of the `X_k` and the row sums of the `G_k^{∘r}`, `1 ≤ r ≤ card κX`, have torsion ratios, then two
nonzero entries in one column of `A` have a torsion ratio. -/
theorem isOfFinOrder_column_of_noPump (A : X → Y → ℂ) {κX κY : Type*} [Fintype κX]
    [Fintype κY] (clX : X → κX) (clY : Y → κY)
    (twin : ∀ x x' y y', clX x = clX x' → clY y = clY y' → A x y = A x' y')
    (mass : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY →
      HasTorsionRatios (fun i => (sqNorm (fun j => A i j ^ k) : ℂ)))
    (rows : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY → ∀ r : ℕ, 0 < r → r ≤ Fintype.card κX →
      HasTorsionRatios (fun i => ∑ z, gram (fun x y => A x y ^ k) i z ^ r))
    (noPump : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY → ¬ IsPump (schur (fun x y => A x y ^ k)))
    {x z : X} {y : Y} (hx : A x y ≠ 0) (hz : A z y ≠ 0) :
    IsOfFinOrder (A x y / A z y) := by
  obtain ⟨k, hk, bound, h⟩ :=
    exists_gram_pow_ne_zero A clY (fun x y y' h => twin x x y y' rfl h) hx hz
  have tor := isOfFinOrder_div_of_gram (fun i j => A i j ^ k) clX
    (fun i i' h => funext fun j => by
      show A i j ^ k = A i' j ^ k
      rw [twin i i' j j h rfl])
    (mass k hk bound) (rows k hk bound) (noPump k hk bound) (x := x) (z := z) (y := y)
    (pow_ne_zero k hx) (pow_ne_zero k hz) h
  rw [← div_pow] at tor
  exact tor.of_pow hk.ne'

section Columns

omit [DecidableEq X]

/-- A common positive exponent for torsion ratios within the columns. -/
theorem exists_pow_eq_pow_of_columns (A : X → Y → ℂ)
    (same : ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → IsOfFinOrder (A x y / A z y)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → A x y ^ n = A z y ^ n := by
  classical
  have each (a : X × X × Y) : ∃ m : ℕ, 0 < m ∧
      (A a.1 a.2.2 ≠ 0 → A a.2.1 a.2.2 ≠ 0 → A a.1 a.2.2 ^ m = A a.2.1 a.2.2 ^ m) := by
    by_cases both : A a.1 a.2.2 ≠ 0 ∧ A a.2.1 a.2.2 ≠ 0
    · obtain ⟨m, hm, e⟩ := (same _ _ _ both.1 both.2).exists_pow_eq_one
      rw [div_pow] at e
      exact ⟨m, hm, fun _ _ => (div_eq_one_iff_eq (pow_ne_zero m both.2)).mp e⟩
    · exact ⟨1, one_pos, fun hx hz => False.elim (both ⟨hx, hz⟩)⟩
  choose m pos he using each
  refine ⟨∏ a, m a, Finset.prod_pos (fun a _ => pos a), fun x z y hx hz => ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (x, z, y))
  rw [hd, pow_mul, pow_mul, he (x, z, y) hx hz]

omit [Fintype Y] in
/-- The power sums at `n` and `2n` of a list whose nonzero entries share
their `n`th power. -/
theorem sum_pow_ne_zero_and_sum_pow_two (f : X → ℂ) {x : X} (hx : f x ≠ 0) {n : ℕ}
    (hn : 0 < n) (same : ∀ i, f i ≠ 0 → f i ^ n = f x ^ n) :
    (∑ i, f i ^ n) ≠ 0 ∧ (∑ i, f i ^ (n * 2)) = (∑ i, f i ^ n) * f x ^ n := by
  classical
  constructor
  · let S := Finset.univ.filter (fun i => f i ≠ 0)
    have pos : 0 < S.card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have sum : ∑ i, f i ^ n = ∑ _i ∈ S, f x ^ n := by
      calc
        _ = ∑ i ∈ S, f i ^ n := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i hi h
          have hz : f i = 0 := by_contra fun nz => h (Finset.mem_filter.mpr ⟨hi, nz⟩)
          rw [hz, zero_pow hn.ne']
        _ = _ := Finset.sum_congr rfl fun i hi => same i (Finset.mem_filter.mp hi).2
    rw [sum, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (pow_ne_zero _ hx)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul, sq]
    by_cases h : f i = 0
    · rw [h, zero_pow hn.ne', zero_mul, zero_mul]
    · rw [same i h]

omit [Fintype Y] in
/-- **Comparison of columns at a fixed exponent** (Section 26). If
the nonzero entries of every column of `A^{∘e}` are equal, a live column `y` of `A^{∘e}` has one
value `c_y` with multiplicity `n_y > 0`; the column sums of `A^{∘e}` and `A^{∘2e}` are `n_y c_y` and
`n_y c_y^2`, so torsion ratios of both make the `c_y` have torsion ratios, and every ratio of
nonzero entries of `A` has a torsion `e`th power. -/
theorem hasTorsionRatios_of_columns_exp (A : X → Y → ℂ) {e : ℕ} (he : 0 < e)
    (same : ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → A x y ^ e = A z y ^ e)
    (cols : HasTorsionRatios (fun j => ∑ i, A i j ^ e))
    (cols2 : HasTorsionRatios (fun j => ∑ i, A i j ^ (e * 2))) :
    HasTorsionRatios (fun p : X × Y => A p.1 p.2) := by
  rintro ⟨x, a⟩ ⟨z, b⟩ ha hb
  obtain ⟨sa, ta⟩ := sum_pow_ne_zero_and_sum_pow_two (fun i => A i a) ha he
    (fun i hi => same i x a hi ha)
  obtain ⟨sb, tb⟩ := sum_pow_ne_zero_and_sum_pow_two (fun i => A i b) hb he
    (fun i hi => same i z b hi hb)
  have na := cols a b sa sb
  have nb := cols2 a b (ne_of_eq_of_ne ta (mul_ne_zero sa (pow_ne_zero e ha)))
    (ne_of_eq_of_ne tb (mul_ne_zero sb (pow_ne_zero e hb)))
  dsimp only at na nb
  rw [ta, tb, mul_div_mul_comm] at nb
  have ratio := isOfFinOrder_div_of_complex nb na
  rw [mul_div_cancel_left₀ _ (div_ne_zero sa sb), ← div_pow] at ratio
  exact ratio.of_pow he.ne'

/-- **Comparison of columns** by the quotient of their power sums at `n`
and `2n`, for a common exponent `n` of the torsion ratios within the
columns. -/
theorem hasTorsionRatios_of_columns (A : X → Y → ℂ)
    (same : ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → IsOfFinOrder (A x y / A z y))
    (cols : ∀ n : ℕ, 0 < n → HasTorsionRatios (fun j => ∑ i, A i j ^ n)) :
    HasTorsionRatios (fun p : X × Y => A p.1 p.2) := by
  obtain ⟨n, hn, samePow⟩ := exists_pow_eq_pow_of_columns A same
  exact hasTorsionRatios_of_columns_exp A hn samePow (cols n hn) (cols (n * 2) (by omega))

end Columns

/-- **The pump extraction of Section 26 on arrays, with the class bounds.** Let the rows and
columns of `A` be constant on the fibres of `clX` and `clY`. If the
squared row norms of the `X_k = A^{∘k}` and the row sums of the
`G_k^{∘r}` have torsion ratios for `1 ≤ k ≤ card κY`,
`1 ≤ r ≤ card κX`, and the column sums of all positive powers of `A`
have torsion ratios, then a table `A` with a ratio of infinite order has
a pump `P_k = G_k ∘ Ḡ_k` with `1 ≤ k ≤ card κY`. -/
theorem exists_isPump_of_nonflat_twin (A : X → Y → ℂ) {κX κY : Type*} [Fintype κX]
    [Fintype κY] (clX : X → κX) (clY : Y → κY)
    (twin : ∀ x x' y y', clX x = clX x' → clY y = clY y' → A x y = A x' y')
    (mass : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY →
      HasTorsionRatios (fun i => (sqNorm (fun j => A i j ^ k) : ℂ)))
    (rows : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY → ∀ r : ℕ, 0 < r → r ≤ Fintype.card κX →
      HasTorsionRatios (fun i => ∑ z, gram (fun x y => A x y ^ k) i z ^ r))
    (cols : ∀ n : ℕ, 0 < n → HasTorsionRatios (fun j => ∑ i, A i j ^ n))
    (bad : ¬ HasTorsionRatios (fun p : X × Y => A p.1 p.2)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κY ∧ IsPump (schur (fun x y => A x y ^ k)) := by
  by_contra hno
  push Not at hno
  exact bad (hasTorsionRatios_of_columns A (fun x z y hx hz =>
    isOfFinOrder_column_of_noPump A clX clY twin mass rows hno hx hz) cols)

/-- **The pump extraction of Section 26 on arrays.** From any nonflat table one of the first
`card Y` powers yields a pump, assuming flat squared norms, Gram power
sums and column power sums. -/
theorem pump_of_nonflat (A : X → Y → ℂ)
    (mass : ∀ k : ℕ, 0 < k → k ≤ Fintype.card Y →
      HasTorsionRatios (fun i => (sqNorm (fun j => A i j ^ k) : ℂ)))
    (rows : ∀ k : ℕ, 0 < k → k ≤ Fintype.card Y → ∀ r : ℕ, 0 < r → r ≤ Fintype.card X →
      HasTorsionRatios (fun i => ∑ z, gram (fun x y => A x y ^ k) i z ^ r))
    (cols : ∀ n : ℕ, 0 < n → HasTorsionRatios (fun j => ∑ i, A i j ^ n))
    (bad : ¬ HasTorsionRatios (fun p : X × Y => A p.1 p.2)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card Y ∧ IsPump (schur (fun x y => A x y ^ k)) :=
  exists_isPump_of_nonflat_twin A id id
    (fun x x' y y' (hx : x = x') (hy : y = y') => by rw [hx, hy]) mass rows cols bad

/-- **The pump extraction of Section 26 on arrays at a fixed exponent.** Let `e > 0` kill
every torsion ratio of two nonzero entries in one column of `A` (for
`e = T(b)` this holds for entries in a field of degree `b`, Section 40).
Then the column sums of `A^{∘e}` and `A^{∘2e}` replace those of all
positive powers in `exists_isPump_of_nonflat_twin`. -/
theorem exists_isPump_of_nonflat_exp (A : X → Y → ℂ) {κX κY : Type*} [Fintype κX]
    [Fintype κY] (clX : X → κX) (clY : Y → κY)
    (twin : ∀ x x' y y', clX x = clX x' → clY y = clY y' → A x y = A x' y')
    {e : ℕ} (he : 0 < e)
    (kill : ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → IsOfFinOrder (A x y / A z y) →
      (A x y / A z y) ^ e = 1)
    (mass : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY →
      HasTorsionRatios (fun i => (sqNorm (fun j => A i j ^ k) : ℂ)))
    (rows : ∀ k : ℕ, 0 < k → k ≤ Fintype.card κY → ∀ r : ℕ, 0 < r → r ≤ Fintype.card κX →
      HasTorsionRatios (fun i => ∑ z, gram (fun x y => A x y ^ k) i z ^ r))
    (cols : HasTorsionRatios (fun j => ∑ i, A i j ^ e))
    (cols2 : HasTorsionRatios (fun j => ∑ i, A i j ^ (e * 2)))
    (bad : ¬ HasTorsionRatios (fun p : X × Y => A p.1 p.2)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κY ∧ IsPump (schur (fun x y => A x y ^ k)) := by
  by_contra hno
  push Not at hno
  refine bad (hasTorsionRatios_of_columns_exp A he (fun x z y hx hz => ?_) cols cols2)
  have h := kill x z y hx hz (isOfFinOrder_column_of_noPump A clX clY twin mass rows hno hx hz)
  rw [div_pow] at h
  exact (div_eq_one_iff_eq (pow_ne_zero e hz)).mp h

/-- **The finite alternative of Section 26 on arrays.** For a table `A` with a ratio of infinite
order and an exponent `e > 0` killing the torsion ratios within its columns, one of the following
`q + q·q' + 2` unaries fails to have torsion ratios, or one of the `q` matrices `P_k` is a pump (`q
= card κY`, `q' = card κX`): the squared row norms of `X_k`, the row sums of `G_k^{∘r}`, the column
sums of `A^{∘e}` and of `A^{∘2e}`. -/
theorem nonflat_unary_or_isPump (A : X → Y → ℂ) {κX κY : Type*} [Fintype κX] [Fintype κY]
    (clX : X → κX) (clY : Y → κY)
    (twin : ∀ x x' y y', clX x = clX x' → clY y = clY y' → A x y = A x' y')
    {e : ℕ} (he : 0 < e)
    (kill : ∀ x z y, A x y ≠ 0 → A z y ≠ 0 → IsOfFinOrder (A x y / A z y) →
      (A x y / A z y) ^ e = 1)
    (bad : ¬ HasTorsionRatios (fun p : X × Y => A p.1 p.2)) :
    (∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κY ∧
        ¬ HasTorsionRatios (fun i => (sqNorm (fun j => A i j ^ k) : ℂ))) ∨
      (∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κY ∧ ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card κX ∧
        ¬ HasTorsionRatios (fun i => ∑ z, gram (fun x y => A x y ^ k) i z ^ r)) ∨
      ¬ HasTorsionRatios (fun j => ∑ i, A i j ^ e) ∨
      ¬ HasTorsionRatios (fun j => ∑ i, A i j ^ (e * 2)) ∨
      ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card κY ∧ IsPump (schur (fun x y => A x y ^ k)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hm, hr, hc1, hc2, hp⟩ := hno
  obtain ⟨k, hk, hkq, hpump⟩ :=
    exists_isPump_of_nonflat_exp A clX clY twin he kill hm hr hc1 hc2 bad
  exact hp k hk hkq hpump

end Extract

end SymPlGH.FiniteType
