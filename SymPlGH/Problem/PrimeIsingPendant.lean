module

public import SymPlGH.Problem.ScaledPrimeAmplitudeProductMaps
public import PlanarHom.Boolean

/-!
# Pendant amplitudes of a prime Ising tensor

For each shore, the rooted value of a pendant edge is the amplitude
on its root times a fixed product of the opposite amplitude sum and
the Ising row sums. At positive primes that scale is nonzero, so the
pendant product classes determine every Laurent side amplitude.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.ProductCompatibility
open SymPlGH.GHStatement
open SymPlGH.Core

private theorem isingKernel_row_sum
    {K : Type} [CommSemiring K] {d : ℕ} (ρ : Fin d → K) (s : Boolean.Cube d) :
    (∑ t : Boolean.Cube d, ∏ j : Fin d, if s j = t j then 1 else ρ j) =
      ∏ j : Fin d, (1 + ρ j) := by
  rw [← Fintype.prod_sum (fun (j : Fin d) (t : Bool) =>
    if s j = t then (1 : K) else ρ j)]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  cases s j <;> simp [add_comm]

/-- Summing the opposite color of an Ising cross edge supplies its
left-side rooted value in the exact coefficient field. -/
theorem isingCross_leftPendant_value
    {X Y L R K : Type} [Fintype Y] [Fintype R] [CommSemiring K]
    {d : ℕ} (M : L → R → K)
    (eL : L ≃ X × Boolean.Cube d) (eR : R ≃ Y × Boolean.Cube d)
    (a : X → K) (b : Y → K) (ρ : Fin d → K)
    (hM : ∀ x y, M x y = a (eL x).1 * b (eR y).1 *
      ∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else ρ j)
    (x : L) :
    (∑ y : R, M x y) = ((∑ j : Y, b j) * ∏ j : Fin d, (1 + ρ j)) * a (eL x).1 := by
  calc
    _ = ∑ y : Y × Boolean.Cube d, a (eL x).1 * b y.1 *
        ∏ j : Fin d, if (eL x).2 j = y.2 j then 1 else ρ j :=
      Fintype.sum_equiv eR _ _ (hM x)
    _ = _ := by
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, isingKernel_row_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ac_rfl

/-- The right-side rooted value uses the column sum of the same tensor. -/
theorem isingCross_rightPendant_value
    {X Y L R K : Type} [Fintype X] [Fintype L] [CommSemiring K]
    {d : ℕ} (M : L → R → K)
    (eL : L ≃ X × Boolean.Cube d) (eR : R ≃ Y × Boolean.Cube d)
    (a : X → K) (b : Y → K) (ρ : Fin d → K)
    (hM : ∀ x y, M x y = a (eL x).1 * b (eR y).1 *
      ∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else ρ j)
    (y : R) :
    (∑ x : L, M x y) = ((∑ j : X, a j) * ∏ j : Fin d, (1 + ρ j)) * b (eR y).1 := by
  apply isingCross_leftPendant_value (fun y x => M x y) eR eL b a ρ _ y
  intro y x
  simpa only [mul_comm (a (eL x).1) (b (eR y).1), eq_comm] using hM x y

private theorem primeAmplitude_embeds
    {K J : Type} [Fintype J] [Field K] [CharZero K]
    (embedding : K →+* ℂ) (v : J → Multiplicative ℤ) :
    embedding (finitePrimeCharacterInField (F := K) J v : Kˣ).val =
      ((((finiteRationalPrimeCharacter J v : ℚˣ) : ℚ) : ℝ) : ℂ) := by
  have h := congrArg Units.val (finitePrimeCharacterInField_toComplex J embedding v)
  change embedding (finitePrimeCharacterInField (F := K) J v : Kˣ).val =
    (finitePrimeCharacter J v : ℂˣ).val at h
  rw [h, finitePrimeCharacter_eq_rationalMap]
  exact (RCLike.ofReal_ratCast _).symm

private theorem primePendantScale_ne_zero
    {K J Y : Type} [Fintype J] [Fintype Y] [Nonempty Y] [Field K] [CharZero K]
    {d : ℕ} (embedding : K →+* ℂ)
    (b : Y → J → Multiplicative ℤ) (ρ : Fin d → J → Multiplicative ℤ) :
    ((∑ j : Y, (finitePrimeCharacterInField (F := K) J (b j) : Kˣ).val) *
      ∏ j : Fin d, (1 + (finitePrimeCharacterInField (F := K) J (ρ j) : Kˣ).val)) ≠ 0 := by
  let realVal (v : J → Multiplicative ℤ) :=
    (((finiteRationalPrimeCharacter J v : ℚˣ) : ℚ) : ℝ)
  have hpos (v : J → Multiplicative ℤ) : 0 < realVal v :=
    Rat.cast_pos.mpr (finiteRationalPrimeCharacter_pos J v)
  have hsum : 0 < ∑ y : Y, realVal (b y) :=
    Finset.sum_pos (fun y _ => hpos (b y)) Finset.univ_nonempty
  have hprod : 0 < ∏ j : Fin d, (1 + realVal (ρ j)) :=
    Finset.prod_pos (fun j _ => add_pos zero_lt_one (hpos (ρ j)))
  let primeVal (v : J → Multiplicative ℤ) :=
    (finitePrimeCharacterInField (F := K) J v : Kˣ).val
  have hEmbedded : embedding ((∑ y : Y, primeVal (b y)) *
      ∏ j : Fin d, (1 + primeVal (ρ j))) =
        (((∑ y : Y, realVal (b y)) * ∏ j : Fin d, (1 + realVal (ρ j))) : ℝ) := by
    have h (v : J → Multiplicative ℤ) :
        embedding (primeVal v) = ((realVal v : ℝ) : ℂ) :=
      primeAmplitude_embeds embedding v
    simp only [map_mul, map_sum, map_prod, map_add, map_one, h,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod,
      Complex.ofReal_add, Complex.ofReal_one]
  intro zero
  rw [zero, map_zero] at hEmbedded
  exact (mul_pos hsum hprod).ne' (Complex.ofReal_eq_zero.mp hEmbedded.symm)

/-- The two pendants at a positive prime specialization simultaneously
supply the product relations for any fixed Laurent side tables. -/
theorem primeIsingPendant_hasProductMaps
    {J X Y L R K : Type} [Fintype J] [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Fintype L] [Fintype R] [Field K] [CharZero K]
    {d : ℕ} (embedding : K →+* ℂ) (M : L → R → K)
    (eL : L ≃ X × Boolean.Cube d) (eR : R ≃ Y × Boolean.Cube d)
    (α : X → J → Multiplicative ℤ) (δ : Y → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (hM : let p := fun v : J → Multiplicative ℤ =>
        (finitePrimeCharacterInField (F := K) J v : Kˣ).val
      ∀ x y, M x y = p (α (eL x).1) * p (δ (eR y).1) *
        ∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else p (β j))
    (z : J → Kˣ) :
    HasProductMaps (fun x => ∑ y : R, M x y)
      (fun x => ∏ j : J, (z j : K) ^ (α (eL x).1 j).toAdd) ∧
    HasProductMaps (fun y => ∑ x : L, M x y)
      (fun y => ∏ j : J, (z j : K) ^ (δ (eR y).1 j).toAdd) := by
  let p (v : J → Multiplicative ℤ) :=
    (finitePrimeCharacterInField (F := K) J v : Kˣ).val
  let cL := (∑ y : Y, p (δ y)) * ∏ j : Fin d, (1 + p (β j))
  let cR := (∑ x : X, p (α x)) * ∏ j : Fin d, (1 + p (β j))
  have hL := fun x =>
    isingCross_leftPendant_value M eL eR (p ∘ α) (p ∘ δ) (p ∘ β) hM x
  have hR := fun y =>
    isingCross_rightPendant_value M eL eR (p ∘ α) (p ∘ δ) (p ∘ β) hM y
  have nonzeroL : cL ≠ 0 := primePendantScale_ne_zero embedding δ β
  have nonzeroR : cR ≠ 0 := primePendantScale_ne_zero embedding α β
  constructor
  · rw [show (fun x => ∑ y : R, M x y) = fun x => cL * p (α (eL x).1) from funext hL]
    exact scaledPrimeAmplitudes_hasProductMaps (fun x => α (eL x).1) cL nonzeroL z
  · rw [show (fun y => ∑ x : L, M x y) = fun y => cR * p (δ (eR y).1) from funext hR]
    exact scaledPrimeAmplitudes_hasProductMaps (fun y => δ (eR y).1) cR nonzeroR z

end SymPlGH.TwoSorted
