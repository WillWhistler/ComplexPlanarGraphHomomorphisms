module

public import SymPlGH.Problem.CyclotomicRootSumPowers
public import SymPlGH.Problem.Odd.OddCharacterTable

/-!
# Hadamard orthogonality of coprime powers and the star anchors

Integral powers coprime to the root period preserve row
orthogonality. At an odd period, this supplies the squared row
pairing needed when the two outer arguments of a star agree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Matrix

/-- An entrywise coprime power of a complex Hadamard root table
is again complex Hadamard. -/
theorem hadamard_entrywisePower_of_coprime {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (orderPositive : 0 < q) (period power : ℕ)
    (positive : 0 < period) (coprime : power.Coprime period)
    (torsion : ∀ i j, H i j ^ period = 1) :
    (Matrix.of fun i j => H i j ^ power).IsHadamard := by
  let H' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => H i j ^ power
  change H'.IsHadamard
  have orderLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    simpa only [Fintype.card_fin, Nat.cast_ne_zero] using orderPositive.ne'
  apply Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => pow_mem (hadamard.apply_mem i j) power) ?_ (isRegular_iff_ne_zero.mpr orderLive)
  apply Matrix.ext
  intro i j
  let term (k : Fin q) := H i k * conj (H j k)
  let weight : ℚ := if i = j then q else 0
  have roots (k : Fin q) : term k ^ period = 1 := by
    simp only [term, mul_pow, ← map_pow, torsion, map_one, mul_one]
  have orthogonal : (1 : ℂ) * (∑ k, term k) = (weight : ℂ) * ∑ _ : Unit, (1 : ℂ) := by
    rw [one_mul, show (∑ k, term k) = complexRowPairing H i j from rfl, complexRowPairing_hadamard H hadamard]
    by_cases eq : i = j <;> simp [weight, eq]
  have twisted := (coprimeRootSum_powers_eq_iff period power positive coprime
    1 weight term (fun _ : Unit => 1) roots (fun _ => one_pow _)).mpr (by
      simpa only [Rat.cast_one] using orthogonal)
  simp only [term, mul_pow, Rat.cast_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_nsmul, mul_one] at twisted
  change (H' * H'ᴴ) i j = _
  rw [Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, H', Matrix.of_apply, Matrix.smul_apply,
    Complex.star_def, ← map_pow, Fintype.card_fin, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    weight, apply_ite Rat.cast, Rat.cast_natCast, Rat.cast_zero] using twisted

/-- The two conjugated arguments of a universal star can be exchanged. -/
theorem universalStar_swap_outer {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (a b c : Fin q) :
    universalStar H a b c = universalStar H c b a := by
  unfold universalStar
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A coprime power transports a represented star value by the
same power on each of its root summands. -/
theorem universalStar_entrywisePower_eq_rootSum_iff {q : ℕ} {I : Type*} [Fintype I]
    (H : Matrix (Fin q) (Fin q) ℂ) (period power : ℕ) (positive : 0 < period) (coprime : power.Coprime period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q)
    (scale : ℚ) (f : I → ℂ) (roots : ∀ i, f i ^ period = 1) :
    universalStar (Matrix.of fun i j => H i j ^ power) a b c = (scale : ℂ) * ∑ i, f i ^ power ↔
      universalStar H a b c = (scale : ℂ) * ∑ i, f i := by
  let term (j : Fin q) := conj (H a j) * H b j ^ 2 * conj (H c j)
  have termRoots (j : Fin q) : term j ^ period = 1 := by
    simp only [term, mul_pow, pow_right_comm _ 2 period, ← map_pow, torsion, map_one, one_pow, mul_one]
  simpa only [term, universalStar, Matrix.of_apply, Complex.star_def, map_pow, mul_pow,
    Rat.cast_inv, Rat.cast_natCast, pow_right_comm _ power 2] using
      coprimeRootSum_powers_eq_iff period power positive coprime (q : ℚ)⁻¹ scale term f termRoots roots

/-- An entrywise coprime power preserves the support of the star. -/
theorem universalStar_entrywisePower_eq_zero_iff {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (period power : ℕ) (positive : 0 < period) (coprime : power.Coprime period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) :
    universalStar (Matrix.of fun i j => H i j ^ power) a b c = 0 ↔ universalStar H a b c = 0 := by
  simpa only [Rat.cast_zero, zero_mul] using universalStar_entrywisePower_eq_rootSum_iff H period power positive
    coprime torsion a b c 0 (fun _ : Unit => 1) (fun _ => one_pow _)

private theorem inverse_order_mul_rowPairing {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (i j : Fin q) :
    (q : ℂ)⁻¹ * complexRowPairing H i j = if i = j then 1 else 0 := by
  have orderLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.isLt.pos.ne'
  rw [complexRowPairing_hadamard H hadamard]
  by_cases eq : i = j <;> simp [eq, orderLive]

/-- Two equal arguments at the first and middle rows leave an
ordinary normalized Hadamard pairing on the third row. -/
theorem universalStar_same_first_middle {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (a c : Fin q) :
    universalStar H a a c = if c = a then 1 else 0 := by
  have pairing : universalStar H a a c = (q : ℂ)⁻¹ * complexRowPairing H a c := by
    unfold universalStar complexRowPairing
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_two, ← mul_assoc (star (H a j)), Unitary.star_mul_self_of_mem (hadamard.apply_mem a j), one_mul]
  rw [pairing, inverse_order_mul_rowPairing H hadamard]
  exact if_congr eq_comm rfl rfl

/-- The equal outer rows leave the pairing of the squared rows. -/
theorem universalStar_same_outer {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b : Fin q) :
    universalStar H a b a = if b = a then 1 else 0 := by
  let H₂ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => H i j ^ 2
  have square : H₂.IsHadamard := hadamard_entrywisePower_of_coprime H hadamard a.isLt.pos
    period 2 odd.pos odd.coprime_two_left torsion
  have pairing : universalStar H a b a = (q : ℂ)⁻¹ * complexRowPairing H₂ b a := by
    unfold universalStar complexRowPairing
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [H₂, Matrix.of_apply, Complex.star_def, map_pow]
    ring
  rw [pairing, inverse_order_mul_rowPairing H₂ square]

end SymPlGH.TwoSorted
