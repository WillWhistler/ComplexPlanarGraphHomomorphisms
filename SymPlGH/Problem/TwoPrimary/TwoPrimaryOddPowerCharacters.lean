module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import SymPlGH.Problem.Odd.OddDerivativeCubeWholeWordTranspose

/-!
# The two original character charts of the discarded power
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.TwoPrimaryOriginalBlock

open scoped Classical

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R} (O : TwoPrimaryOriginalBlock D)
  {G : Type*} [CommGroup G] [Fintype G]

private def asAddCharacters (H : Type*) [CommGroup H] : (H →* ℂˣ) ≃ AddChar (Additive H) ℂ :=
  let wrap : H ≃* Multiplicative (Additive H) :=
    { toFun := fun x => Multiplicative.ofAdd (Additive.ofMul x)
      invFun := fun x => x.toAdd.toMul
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv : (H →* ℂˣ) ≃ (H →* ℂ)).trans
    (wrap.monoidHomCongrLeftEquiv.trans AddChar.toMonoidHomEquiv.symm)

private theorem asAddCharacters_apply {H : Type*} [CommGroup H] (χ : H →* ℂˣ) (x : H) :
    asAddCharacters H χ (Additive.ofMul x) = (χ x : ℂ) := rfl

private def coprimePower (H : Type*) [CommGroup H] (e : ℕ) (coprime : (Nat.card H).Coprime e) : H ≃ H :=
  Equiv.ofBijective (fun x => x ^ e) coprime.pow_left_bijective

variable (embed : P.field.K →+* ℂ)
  (rows : Fin m ≃ G) (cols : Fin m ≃ (G →* ℂˣ))

/-- In the dephased chart, the complement kills the retained
interaction and acts bijectively on both odd character alphabets. -/
theorem exists_oddPowerCharacterCharts
    (odd : Odd (Nat.card G))
    (read : ∀ a b, embed (O.oddBlock a b) = (cols b (rows a) : ℂ))
    (gauge : ∀ side i, O.gauge side i = 1) :
    ∃ (left : Fin q ≃ AddChar (Additive (G →* ℂˣ)) ℂ × Fin n)
      (right : Fin q ≃ AddChar (Additive G) ℂ × Fin n),
      (∀ i j, embed (P.block i j ^ D.period.twoPeriod) =
        (left i).1 (Additive.ofMul (cols (D.discarded true j)))) ∧
      ∀ i j, embed (P.block i j ^ D.period.twoPeriod) =
        (right j).1 (Additive.ofMul (rows (D.discarded false i))) := by
  have periodCoprime : (Nat.card G).Coprime D.period.twoPeriod :=
    (Nat.coprime_two_right.mpr odd).pow_right _
  have dualCard : Nat.card (G →* ℂˣ) = Nat.card G :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  let leftChart := (rows.trans (coprimePower G D.period.twoPeriod periodCoprime)).trans
    ((CommGroup.monoidHomMonoidHomEquiv G ℂ).symm.toEquiv.trans (asAddCharacters (G →* ℂˣ)))
  let rightChart := (cols.trans (coprimePower (G →* ℂˣ) D.period.twoPeriod (dualCard.symm ▸ periodCoprime))).trans
    (asAddCharacters G)
  let left := (D.powered.onShore false).rowNumber.trans (leftChart.prodCongr (Equiv.refl (Fin n)))
  let right := (D.powered.onShore true).rowNumber.trans (rightChart.prodCongr (Equiv.refl (Fin n)))
  have powered (i j : Fin q) :
      embed (P.block i j ^ D.period.twoPeriod) =
        (cols (D.discarded true j) (rows (D.discarded false i)) : ℂ) ^ D.period.twoPeriod := by
    rw [O.entry_read i j,gauge,gauge,one_mul,mul_one,mul_pow,D.powered.coreRoot,mul_one,map_pow,read]
  refine ⟨left,right,fun i j => (powered i j).trans ?_,fun i j => (powered i j).trans ?_⟩
  · change _ = asAddCharacters (G →* ℂˣ)
      ((CommGroup.monoidHomMonoidHomEquiv G ℂ).symm (rows (D.discarded false i) ^ D.period.twoPeriod))
      (Additive.ofMul (cols (D.discarded true j)))
    rw [asAddCharacters_apply,CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply,map_pow,Units.val_pow_eq_pow_val]
  · change _ = asAddCharacters G ((cols (D.discarded true j)) ^ D.period.twoPeriod)
      (Additive.ofMul (rows (D.discarded false i)))
    rw [asAddCharacters_apply,MonoidHom.pow_apply,Units.val_pow_eq_pow_val]

/-- Every prime in the odd colour group occurs in the supplied
entry period. The size of the group need not divide this period. -/
theorem oddPower_cardPrimes
    (read : ∀ a b, embed (O.oddBlock a b) = (cols b (rows a) : ℂ))
    (roots : ∀ a b, O.oddBlock a b ^ D.period.oddPart = 1) (p : ℕ) (prime : p.Prime)
    (divides : p ∣ Nat.card G) : p ∣ D.period.oddPart := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' (G := G) p divides
  have power : x ^ D.period.oddPart = 1 := by
    apply (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp
    intro χ
    apply Units.ext
    obtain ⟨a,rfl⟩ := rows.surjective x
    obtain ⟨b,rfl⟩ := cols.surjective χ
    rw [map_pow,map_one,Units.val_pow_eq_pow_val,← read,← map_pow,roots,map_one,Units.val_one]
  simpa only [ord] using orderOf_dvd_of_pow_eq_one power

end SymPlGH.TwoSorted.TwoPrimaryOriginalBlock
