module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseWord

/-!
# Reassembling the original whole-word field

On the live support the two complementary positive powers recover
the original vertex datum. Constancy of the odd power in a retained
fibre gives an odd table on the discarded colours. Empty support
gives the zero table.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

noncomputable section

namespace TwoPrimaryProjectionPeriod

variable (D : TwoPrimaryProjectionPeriod)

/-- The complementary CRT power can be chosen positive. -/
theorem exists_positive_oddPower :
    ∃ p : ℕ, 0 < p ∧ D.power + p ≡ 1 [MOD D.fullPeriod] ∧
      D.twoPeriod ∣ p ∧ p ≡ 1 [MOD D.oddPart] := by
  let p := 1 + D.fullPeriod - D.power % D.fullPeriod
  have bound := Nat.mod_lt D.power D.fullPeriod_pos
  have positive : 0 < p := by dsimp [p]; omega
  have sum : D.power % D.fullPeriod + p = 1 + D.fullPeriod := by dsimp [p]; omega
  have residue := (Nat.mod_modEq D.power D.fullPeriod).symm.add_right p
  rw [sum] at residue
  have extra : 1 + D.fullPeriod ≡ 1 [MOD D.fullPeriod] := by
    simpa only [Nat.add_zero] using (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have recombine := residue.trans extra
  have two := recombine.of_dvd (dvd_mul_right D.twoPeriod D.oddPart)
  have pureTwo : p ≡ 0 [MOD D.twoPeriod] := by
    have compared := (D.power_mod_two.add_right p).symm.trans two
    exact Nat.ModEq.add_left_cancel' 1 (by simpa only [Nat.add_zero] using compared)
  have odd := recombine.of_dvd (dvd_mul_left D.oddPart D.twoPeriod)
  have shift : D.power ≡ 0 [MOD D.oddPart] := Nat.modEq_zero_iff_dvd.mpr D.odd_dvd_power
  exact ⟨p,positive,recombine,Nat.modEq_zero_iff_dvd.mp pureTwo,
    by simpa only [Nat.zero_add] using (shift.add_right p).symm.trans odd⟩

end TwoPrimaryProjectionPeriod

namespace TwoPrimaryMarkLift

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  (O : TwoPrimaryOriginalBlock D)

/-- The odd field may include its fixed nonzero scalar. Its exact
factor law is required only for a nonzero whole source word. -/
structure WholeWordOddFields where
  localWeight : (side : Bool) → List (ShoreMark P side) → ℕ → Fin m → P.field.K
  factor : ∀ side word degree i,
    EffectiveProduct.markGrade R side word ≡ degree [MOD D.projectedOrder side] →
    (¬ ∀ j, sourceWordValue P side word j = 0) →
    D.fullDatum O side word degree i =
      localWeight side word degree (D.discarded side i) *
        (D.projectedWordValue side word (D.retained side i) * D.phase side (D.retained side i) ^ degree)

namespace WholeWordOddFields

variable {O} (F : WholeWordOddFields O)

/-- On the zero-product branch the entire odd field is zero. -/
def weight (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ) (a : Fin m) : P.field.K :=
  if ∀ i, sourceWordValue P side word i = 0 then 0 else F.localWeight side word degree a

/-- If the source word value vanishes at every colour, the reassembled weight is zero. -/
theorem weight_zero (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ)
    (zero : ∀ i, sourceWordValue P side word i = 0) (a : Fin m) :
    F.weight side word degree a = 0 := ite_eq_left zero

/-- For a legal degree, the full datum at a colour is the reassembled weight at its discarded part
    times the projected word value. -/
theorem datum_eq (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ) (i : Fin q)
    (legal : EffectiveProduct.markGrade R side word ≡ degree [MOD D.projectedOrder side]) :
    D.fullDatum O side word degree i =
      F.weight side word degree (D.discarded side i) *
        (D.projectedWordValue side word (D.retained side i) * D.phase side (D.retained side i) ^ degree) := by
  by_cases zero : ∀ j, sourceWordValue P side word j = 0
  · simp only [F.weight_zero side word degree zero,fullDatum,zero,zero_mul]
  · exact (F.factor side word degree i legal zero).trans
      (by first | rw [weight,ite_eq_right zero] | (rw [weight]; dsimp only; rw [ite_eq_right zero]))

end WholeWordOddFields

end TwoPrimaryMarkLift
end
end SymPlGH.TwoSorted
