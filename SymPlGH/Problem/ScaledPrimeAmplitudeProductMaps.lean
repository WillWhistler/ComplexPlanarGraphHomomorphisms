module

public import SymPlGH.Core.SplitPrimeCharacterField
public import SymPlGH.Core.PhaseExponentReplacementHom
public import PlanarHom.ProductCompatibility

/-!
# Product interpolation for prime-coordinate amplitudes

A fixed nonzero scale cancels in collisions between products of
equal length. The prime-coordinate character then recovers the total
exponent. The same exponent determines the value under any nonzero
specialization of the generators, including their inverses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.Core
open PlanarHom.ProductCompatibility

private theorem list_scaledCharacter_product
    {I E K : Type} [CommMonoid E] [Field K]
    (n : I → E) (χ : E →* Kˣ) (c : K) (word : List I) :
    (word.map (fun i => c * (χ (n i) : K))).prod =
      c ^ word.length * (χ (word.map n).prod : K) := by
  induction word with
  | nil => simp
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons,
      pow_succ, map_mul, Units.val_mul]
    ac_rfl

/-- Equal-length collisions of a scaled injective character are
compatible with any character of the same exponent group. -/
theorem scaledCharacter_hasProductMaps
    {I E K : Type} [CommMonoid E] [Field K]
    (n : I → E) (χ ψ : E →* Kˣ) (hχ : Function.Injective χ)
    (c : K) (hc : c ≠ 0) :
    HasProductMaps (fun i => c * (χ (n i) : K)) (fun i => (ψ (n i) : K)) := by
  apply hasProductMaps_of_compatible
  intro first second length _ _ eq
  rw [list_scaledCharacter_product n χ c first,
    list_scaledCharacter_product n χ c second, length] at eq
  have hexp := hχ (Units.val_injective (mul_left_cancel₀ (pow_ne_zero _ hc) eq))
  have hψ (word : List I) : (word.map (fun i => (ψ (n i) : K))).prod =
      (ψ (word.map n).prod : K) := by
    simpa only [one_mul, one_pow] using list_scaledCharacter_product n ψ 1 word
  rw [hψ, hψ, hexp]

/-- A scaled prime specialization supplies the collision hypothesis
for a different field specialization of the same local amplitudes. -/
theorem scaledPrimeAmplitudes_hasProductMaps
    {I J K : Type} [Fintype J] [Field K] [CharZero K]
    (exponent : I → J → Multiplicative ℤ) (c : K) (hc : c ≠ 0)
    (z : J → Kˣ) :
    HasProductMaps
      (fun i => c * ((finitePrimeCharacterInField (F := K) J (exponent i) : Kˣ) : K))
      (fun i => ∏ j : J, (z j : K) ^ (exponent i j).toAdd) := by
  let χ := finitePrimeCharacterInField (F := K) J
  have hinj : Function.Injective χ := by
    intro a b h
    apply finiteRationalPrimeCharacter_injective J
    apply Units.val_injective
    exact Rat.cast_injective (α := K) (congrArg Units.val h)
  let ψ := phaseExponentReplacementHom
    (1 : (J → Multiplicative ℤ) →* Kˣ) (MonoidHom.id _) z
  have evaluate (i : I) :
      (ψ (exponent i) : K) = ∏ j : J, (z j : K) ^ (exponent i j).toAdd := by
    dsimp [ψ]
    rw [phaseExponentReplacementHom_val]
    simp
  simpa only [evaluate] using scaledCharacter_hasProductMaps exponent χ ψ hinj c hc

end SymPlGH.GHStatement
