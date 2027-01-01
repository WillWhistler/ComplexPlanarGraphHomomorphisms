module

public import SymPlGH.Paper.Section14WireSystemPrinted
public import SymPlGH.Paper.Section14StepsSquareRangeHalf
public import SymPlGH.Paper.WireSystemRouteReplica

/-!
# Lemma 14.12 (the squares), as printed

* `squares_printed_of_classes`: square classes `Q` of a matrix `C'` with factors of order dividing `h`, read on
  colours `Fin n` through a bijection, give the printed form: one size `t` of the classes on both sides, maps
  onto a set of `n/t` elements with all fibres of size `t`, the twin classes of `C^{∘2}` (rows, respectively
  columns, proportional) as their fibres, factors of order dividing `h` and a complex Hadamard class matrix of
  order `n/t`.
* `lemma_14_12_printed`: Lemma 14.12 at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB3

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.Decision.ReplicaDatum
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSystemDatum
open scoped BigOperators

section Classes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {C' : Matrix ι ι ℂ}

/-- The squares of the entries in the square classes have modulus one. -/
theorem classes_sq_unit (Q : SquareClasses C' (Fin m)) (x y : ι) :
    star (C' x y ^ 2) * C' x y ^ 2 = 1 := by
  rw [Q.sq, star_mul', star_mul']
  have h1 := Q.α_unit x
  have h2 := Q.β_unit y
  have h3 := Q.K_unit (Q.clL x) (Q.clR y)
  linear_combination (star (Q.β y) * Q.β y * star (Q.K (Q.clL x) (Q.clR y)) * Q.K (Q.clL x) (Q.clR y)) * h1 +
    (star (Q.K (Q.clL x) (Q.clR y)) * Q.K (Q.clL x) (Q.clR y)) * h2 + h3

/-- **Rows of `C^{∘2}` are proportional exactly within a left square class.** -/
theorem classes_rows_iff (Q : SquareClasses C' (Fin m)) (x x' : ι) :
    Q.clL x = Q.clL x' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ y, C' x y ^ 2 = c * C' x' y ^ 2 := by
  constructor
  · intro same
    refine ⟨Q.α x * star (Q.α x'), ?_, fun y => ?_⟩
    · intro zero
      have h := Q.α_unit x
      have h' := Q.α_unit x'
      have vanish : Q.α x = 0 := by linear_combination (Q.α x') * zero - Q.α x * h'
      rw [vanish, mul_zero] at h
      exact zero_ne_one h
    · rw [Q.sq, Q.sq, same]
      have h' := Q.α_unit x'
      linear_combination (-(Q.α x * Q.β y * Q.K (Q.clL x') (Q.clR y))) * h'
  · rintro ⟨c, hc, prop⟩
    by_contra differ
    have pairing : ∑ y, C' x y ^ 2 * star (C' x' y ^ 2) = c * (Fintype.card ι : ℂ) := by
      have each : ∀ y, C' x y ^ 2 * star (C' x' y ^ 2) = c := fun y => by
        rw [prop y, mul_assoc, mul_comm (C' x' y ^ 2), classes_sq_unit Q, mul_one]
      simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have classes : ∑ y, C' x y ^ 2 * star (C' x' y ^ 2) = 0 := by
      have each : ∀ y, C' x y ^ 2 * star (C' x' y ^ 2) =
          Q.α x * star (Q.α x') * (Q.K (Q.clL x) (Q.clR y) * star (Q.K (Q.clL x') (Q.clR y))) := fun y => by
        rw [Q.sq, Q.sq, star_mul', star_mul']
        have h := Q.β_unit y
        linear_combination (Q.α x * star (Q.α x') * Q.K (Q.clL x) (Q.clR y) * star (Q.K (Q.clL x') (Q.clR y))) * h
      simp only [each]
      rw [← Finset.mul_sum, Q.sum_clR (M := ℂ) (fun J => Q.K (Q.clL x) J * star (Q.K (Q.clL x') J)), Q.K_row,
        ite_eq_right differ, smul_zero, mul_zero]
    have live : (Fintype.card ι : ℂ) ≠ 0 := by have : Nonempty ι := ⟨x⟩; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [classes] at pairing
    exact mul_ne_zero hc live pairing.symm

/-- **Columns of `C^{∘2}` are proportional exactly within a right square class.** -/
theorem classes_cols_iff (Q : SquareClasses C' (Fin m)) (y y' : ι) :
    Q.clR y = Q.clR y' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, C' x y ^ 2 = c * C' x y' ^ 2 := by
  constructor
  · intro same
    refine ⟨Q.β y * star (Q.β y'), ?_, fun x => ?_⟩
    · intro zero
      have h := Q.β_unit y
      have h' := Q.β_unit y'
      have vanish : Q.β y = 0 := by linear_combination (Q.β y') * zero - Q.β y * h'
      rw [vanish, mul_zero] at h
      exact zero_ne_one h
    · rw [Q.sq, Q.sq, same]
      have h' := Q.β_unit y'
      linear_combination (-(Q.α x * Q.β y * Q.K (Q.clL x) (Q.clR y'))) * h'
  · rintro ⟨c, hc, prop⟩
    by_contra differ
    have pairing : ∑ x, C' x y ^ 2 * star (C' x y' ^ 2) = c * (Fintype.card ι : ℂ) := by
      have each : ∀ x, C' x y ^ 2 * star (C' x y' ^ 2) = c := fun x => by
        rw [prop x, mul_assoc, mul_comm (C' x y' ^ 2), classes_sq_unit Q, mul_one]
      simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have classes : ∑ x, C' x y ^ 2 * star (C' x y' ^ 2) = 0 := by
      have each : ∀ x, C' x y ^ 2 * star (C' x y' ^ 2) =
          Q.β y * star (Q.β y') * (star (Q.K (Q.clL x) (Q.clR y')) * Q.K (Q.clL x) (Q.clR y)) := fun x => by
        rw [Q.sq, Q.sq, star_mul', star_mul']
        have h := Q.α_unit x
        linear_combination (Q.β y * star (Q.β y') * Q.K (Q.clL x) (Q.clR y) * star (Q.K (Q.clL x) (Q.clR y'))) * h
      simp only [each]
      rw [← Finset.mul_sum, Q.sum_clL (M := ℂ) (fun I => star (Q.K I (Q.clR y')) * Q.K I (Q.clR y)), Q.K_col,
        ite_eq_right (Ne.symm differ), smul_zero, mul_zero]
    have live : (Fintype.card ι : ℂ) ≠ 0 := by have : Nonempty ι := ⟨y⟩; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [classes] at pairing
    exact mul_ne_zero hc live pairing.symm

/-- **The printed form of the square classes.** Square classes of `C'` with factors of order dividing `h`, read
on the colours `Fin n` through a bijection `e₀` with `C x y = C' (e₀ x) (e₀ y)`: the classes have one size `t`
on both sides; there are maps `ι`, `ȷ` onto `Fin (n / t)` with all fibres of size `t`, whose fibres are the twin
classes of `C^{∘2}` (the sets of proportional rows, respectively columns); factors `α_x`, `β_y` with
`α_x^h = β_y^h = 1`; and a complex Hadamard matrix `K` of order `n / t` with `C(x,y)^2 = α_x β_y K(ι x, ȷ y)`. -/
theorem squares_printed_of_classes {n h : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (e₀ : Fin n ≃ ι)
    (hC : ∀ x y, C x y = C' (e₀ x) (e₀ y)) (Q : SquareClasses C' (Fin m)) (half : Q.HalfOrders h) :
    ∃ t : ℕ, 0 < t ∧ t ∣ n ∧
      ∃ (cl : Fin n → Fin (n / t)) (kl : Fin n → Fin (n / t)) (α β : Fin n → ℂ)
        (K : Matrix (Fin (n / t)) (Fin (n / t)) ℂ),
        Function.Surjective cl ∧ Function.Surjective kl ∧
        (∀ a, (Finset.univ.filter fun x => cl x = a).card = t) ∧
        (∀ b, (Finset.univ.filter fun y => kl y = b).card = t) ∧
        (∀ x x', cl x = cl x' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ y, C x y ^ 2 = c * C x' y ^ 2) ∧
        (∀ y y', kl y = kl y' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, C x y ^ 2 = c * C x y' ^ 2) ∧
        (∀ x, α x ^ h = 1) ∧ (∀ y, β y ^ h = 1) ∧ K.IsHadamard ∧
        ∀ x y, C x y ^ 2 = α x * β y * K (cl x) (kl y) := by
  have cardι : Fintype.card ι = n := by rw [← Fintype.card_congr e₀, Fintype.card_fin]
  have count : n = m * Q.t := by
    have h := Q.card_eq
    rw [cardι, Fintype.card_fin] at h
    exact_mod_cast h
  have hm : n / Q.t = m := by rw [count, Nat.mul_div_cancel _ Q.t_pos]
  let e : Fin m ≃ Fin (n / Q.t) := finCongr hm.symm
  have fibre (f : ι → Fin m) (hf : ∀ I, (Finset.univ.filter fun y => f y = I).card = Q.t) (a : Fin (n / Q.t)) :
      (Finset.univ.filter fun x : Fin n => e (f (e₀ x)) = a).card = Q.t := by
    calc (Finset.univ.filter fun x : Fin n => e (f (e₀ x)) = a).card
        = Fintype.card {x : Fin n // f (e₀ x) = e.symm a} := by
          rw [Fintype.card_subtype]
          congr 1
      _ = Fintype.card {y : ι // f y = e.symm a} :=
          Fintype.card_congr (e₀.subtypeEquiv fun _ => Iff.rfl)
      _ = Q.t := by rw [Fintype.card_subtype, hf]
  have onto (f : ι → Fin m) (hf : ∀ I, (Finset.univ.filter fun y => f y = I).card = Q.t) :
      Function.Surjective fun x : Fin n => e (f (e₀ x)) := by
    intro a
    have pos : 0 < (Finset.univ.filter fun x : Fin n => e (f (e₀ x)) = a).card := by
      rw [fibre f hf a]; exact Q.t_pos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp pos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  refine ⟨Q.t, Q.t_pos, ⟨m, by rw [count, mul_comm]⟩, fun x => e (Q.clL (e₀ x)), fun y => e (Q.clR (e₀ y)),
    fun x => Q.α (e₀ x), fun y => Q.β (e₀ y), Matrix.reindex e e Q.K, onto Q.clL Q.fibL, onto Q.clR Q.fibR,
    fibre Q.clL Q.fibL, fibre Q.clR Q.fibR, fun x x' => ?_, fun y y' => ?_, fun x => half.1 _,
    fun y => half.2 _, Q.hadK.reindex e e, fun x y => ?_⟩
  · simp only [EmbeddingLike.apply_eq_iff_eq, hC]
    rw [classes_rows_iff Q]
    constructor
    · rintro ⟨c, hc, p⟩; exact ⟨c, hc, fun y => p (e₀ y)⟩
    · rintro ⟨c, hc, p⟩; exact ⟨c, hc, fun y => by simpa using p (e₀.symm y)⟩
  · simp only [EmbeddingLike.apply_eq_iff_eq, hC]
    rw [classes_cols_iff Q]
    constructor
    · rintro ⟨c, hc, p⟩; exact ⟨c, hc, fun x => p (e₀ x)⟩
    · rintro ⟨c, hc, p⟩; exact ⟨c, hc, fun x => by simpa using p (e₀.symm x)⟩
  · rw [hC, Q.sq]
    simp [Matrix.reindex_apply]

end Classes

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.12 (the squares)**, under the printed hypothesis only: at an even datum `W` of finite raw type,
with matrix `C = blockMatrix D` of order `n = q` and period `ℓ`, the matrix `C^{∘2}` is a twinned Hadamard matrix
whose twin classes have one size `t` on both sides: there are maps `ι`, `ȷ` from the left and from the right
colours onto a set of `n/t` elements, with all fibres of size `t`, the fibres being the twin classes of
`C^{∘2}` (its sets of proportional rows, respectively columns); roots of unity `α_x`, `β_y` whose orders divide
`ℓ/2`; and a complex Hadamard matrix `K` of order `n/t`, such that `C(x,y)^2 = α_x β_y K(ι(x), ȷ(y))` for all
`x`, `y`. -/
theorem lemma_14_12_printed {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    ∃ t : ℕ, 0 < t ∧ t ∣ q ∧
      ∃ (cl : Fin q → Fin (q / t)) (kl : Fin q → Fin (q / t)) (α β : Fin q → ℂ)
        (K : Matrix (Fin (q / t)) (Fin (q / t)) ℂ),
        Function.Surjective cl ∧ Function.Surjective kl ∧
        (∀ a, (Finset.univ.filter fun x => cl x = a).card = t) ∧
        (∀ b, (Finset.univ.filter fun y => kl y = b).card = t) ∧
        (∀ x x', cl x = cl x' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ y, blockMatrix D x y ^ 2 = c * blockMatrix D x' y ^ 2) ∧
        (∀ y y', kl y = kl y' ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, blockMatrix D x y ^ 2 = c * blockMatrix D x y' ^ 2) ∧
        (∀ x, α x ^ (period / 2) = 1) ∧ (∀ y, β y ^ (period / 2) = 1) ∧ K.IsHadamard ∧
        ∀ x y, blockMatrix D x y ^ 2 = α x * β y * K (cl x) (kl y) := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, -, -, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  obtain ⟨wide, ev⟩ := two_le_period_even hev' (dvd_refl period) (dvd_refl period)
  have classes := fun l r => exists_squareClasses _ pos wide ev l r torsion had (fun s => finite _ _)
  obtain ⟨m, Q, half⟩ := classes (dvd_refl period) (dvd_refl period)
  refine squares_printed_of_classes (blockMatrix D) (finCongr (pow_one q).symm) (fun x y => ?_) Q half
  rw [finCongr_apply, finCongr_apply, (carriesWeights_fullDegree C CE).1,
    SymPlGH.Paper.WireSystemRoute.digits_one_cast, SymPlGH.Paper.WireSystemRoute.digits_one_cast]

end Datum

end SymPlGH.Paper.PrintedFirstB3
