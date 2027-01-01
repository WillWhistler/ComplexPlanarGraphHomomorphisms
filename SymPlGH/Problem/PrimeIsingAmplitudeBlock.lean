module

public import SymPlGH.Core.Finite.FinitePrimeSeparation
public import SymPlGH.Core.PhaseExponentReplacementHom
public import PlanarHom.Structures

/-!
# Prime exponents of Ising tensor amplitudes

The nonnegative Ising block forms have explicit amplitude and
interaction coordinates when all supported entries are rational prime
products. Diagonal entries give the squares of the amplitudes in a
positive block. A fixed cross entry normalizes the opposite shores of a
bipartite block so that both amplitude vectors are prime products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.Core
open PlanarHom
open PlanarHom.Structures

/-- A rational prime-coordinate product, viewed as a real value. -/
def realPrimeCharacter (J : Type) [Fintype J] : (J → Multiplicative ℤ) →* ℝ :=
  ((Rat.castHom ℝ).toMonoidHom.comp (Units.coeHom ℚ)).comp
    (finiteRationalPrimeCharacter J)

/-- The real prime character of an exponent vector is the rational prime character viewed as a real
    number. -/
theorem realPrimeCharacter_eq (J : Type) [Fintype J] (v : J → Multiplicative ℤ) :
    realPrimeCharacter J v = (((finiteRationalPrimeCharacter J v : ℚˣ) : ℚ) : ℝ) := rfl

private theorem realPrimeCharacter_div
    (J : Type) [Fintype J] (v w : J → Multiplicative ℤ) :
    realPrimeCharacter J (v / w) =
      realPrimeCharacter J v / realPrimeCharacter J w := by
  simp only [realPrimeCharacter_eq, map_div]

/-- The real prime character is injective. -/
theorem realPrimeCharacter_injective (J : Type) [Fintype J] :
    Function.Injective (realPrimeCharacter J) := by
  intro v w h
  apply finiteRationalPrimeCharacter_injective J
  apply Units.val_injective
  exact Rat.cast_injective (α := ℝ) h

/-- One rectangular Ising chart at distinct primes determines exact
group coordinates. A zero-bit cross entry reads each left level.
Dividing by the anchor cross entry gives each right level and each
single-bit interaction coordinate. -/
theorem rectangularPrimeExponents_of_tensor
    {J X Y : Type} [Fintype J] {d : ℕ}
    (n : (X × Boolean.Cube d) → (Y × Boolean.Cube d) → J → Multiplicative ℤ)
    (x₀ : X) (y₀ : Y) (a : X → ℝ) (b : Y → ℝ) (ρ : Fin d → ℝ)
    (ha : a x₀ ≠ 0) (hb : b y₀ ≠ 0)
    (h : ∀ x y s t, realPrimeCharacter J (n (x, s) (y, t)) =
      a x * b y * Boolean.tensor ρ s t) :
    let zero : Boolean.Cube d := fun _ => false
    let base := n (x₀, zero) (y₀, zero)
    let α := fun x => n (x, zero) (y₀, zero)
    let δ := fun y => n (x₀, zero) (y, zero) / base
    let β := fun r => n (x₀, zero) (y₀, Boolean.unitBit r) / base
    (∀ x, realPrimeCharacter J (α x) = a x * b y₀) ∧
    (∀ y, realPrimeCharacter J (δ y) = b y / b y₀) ∧
    (∀ r, realPrimeCharacter J (β r) = ρ r) ∧
    ∀ x y s t, n (x, s) (y, t) = α x * δ y *
      ∏ j : Fin d, if s j = t j then 1 else β j := by
  let zero : Boolean.Cube d := fun _ => false
  let base := n (x₀, zero) (y₀, zero)
  let α := fun x => n (x, zero) (y₀, zero)
  let δ := fun y => n (x₀, zero) (y, zero) / base
  let β := fun r => n (x₀, zero) (y₀, Boolean.unitBit r) / base
  have hA (x : X) : realPrimeCharacter J (α x) = a x * b y₀ := by
    simpa only [α, Boolean.tensor_diag, mul_one] using h x y₀ zero zero
  have hbase : realPrimeCharacter J base = a x₀ * b y₀ := hA x₀
  have hB (y : Y) : realPrimeCharacter J (δ y) = b y / b y₀ := by
    rw [show δ y = n (x₀, zero) (y, zero) / base from rfl,
      realPrimeCharacter_div, h, hbase, Boolean.tensor_diag, mul_one]
    field_simp [ha, hb]
  have hRho (j : Fin d) : realPrimeCharacter J (β j) = ρ j := by
    rw [show β j = n (x₀, zero) (y₀, Boolean.unitBit j) / base from rfl,
      realPrimeCharacter_div, h, hbase, show zero = (fun _ => false) from rfl,
      Boolean.tensor_unitBit]
    exact mul_div_cancel_left₀ _ (mul_ne_zero ha hb)
  refine ⟨hA, hB, hRho, ?_⟩
  intro x y s t
  apply realPrimeCharacter_injective J
  rw [map_mul, map_mul, hA, hB, map_prod, h]
  have hkernel : (∏ j : Fin d,
      realPrimeCharacter J (if s j = t j then 1 else β j)) =
      Boolean.tensor ρ s t := by
    simp only [Boolean.tensor, Boolean.W]
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp [hRho]
  rw [hkernel]
  field_simp [hb]

/-- A support block with explicit positive amplitude coordinates in
one rational prime group. -/
inductive PrimeIsingAmplitudeBlock {C : Type} (J : Type) [Fintype J]
    (M : Matrix C C ℝ) : Prop
  | zero (e : C ≃ Unit) (hM : ∀ i j, M i j = 0) : PrimeIsingAmplitudeBlock J M
  | positive (k d : ℕ) (hk : 0 < k)
      (a : Fin k → J → Multiplicative ℤ) (ρ : Fin d → J → Multiplicative ℤ)
      (e : C ≃ Fin k × Boolean.Cube d)
      (hM : ∀ i j, M i j =
        Real.sqrt (realPrimeCharacter J (a (e i).1)) *
        Real.sqrt (realPrimeCharacter J (a (e j).1)) *
          Boolean.tensor (fun r => realPrimeCharacter J (ρ r)) (e i).2 (e j).2) :
      PrimeIsingAmplitudeBlock J M
  | bipartite (k l d : ℕ) (hk : 0 < k) (hl : 0 < l)
      (a : Fin k → J → Multiplicative ℤ) (b : Fin l → J → Multiplicative ℤ)
      (ρ : Fin d → J → Multiplicative ℤ)
      (e : C ≃ (Fin k ⊕ Fin l) × Boolean.Cube d)
      (hM : ∀ i j, M i j =
        bipartiteAmplitude (fun x => realPrimeCharacter J (a x))
          (fun y => realPrimeCharacter J (b y)) (e i).1 (e j).1 *
        Boolean.tensor (fun r => realPrimeCharacter J (ρ r)) (e i).2 (e j).2) :
      PrimeIsingAmplitudeBlock J M

end SymPlGH.GHStatement
