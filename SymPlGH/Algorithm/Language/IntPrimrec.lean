module

public import SymPlGH.Decision.Rational

/-!
# Further primitive recursive integer operations

`SymPlGH.Decision.Rational` provides integer addition,
multiplication, the cast from `ℕ`, `Int.natAbs` and division by a natural.
This file adds negation, subtraction, `Int.toNat` and the order test, the
remaining integer primitives of the embedded language (used by the tests of
Theorem 41.3 and Lemma 17.29).
-/

@[expose] public section

namespace SymPlGH.Algorithm.Language

open SymPlGH.Decision

/-- Integer negation is primitive recursive. -/
theorem intNeg_primrec : Primrec (fun z : ℤ => -z) :=
  (intMul_primrec.comp (Primrec.const (-1)) Primrec.id).of_eq fun z => neg_one_mul z

/-- Integer subtraction is primitive recursive. -/
theorem intSub_primrec : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (intAdd_primrec.comp Primrec.fst (intNeg_primrec.comp Primrec.snd)).to₂.of_eq
    fun a b => (sub_eq_add_neg a b).symm

/-- The positive part `Int.toNat` is primitive recursive. -/
theorem intToNat_primrec : Primrec Int.toNat :=
  (Primrec.nat_div.comp (intNatAbs_primrec.comp (intAdd_primrec.comp Primrec.id
    (intNatCast_primrec.comp intNatAbs_primrec))) (Primrec.const 2)).of_eq fun z => by
      cases z with
      | ofNat n =>
          show ((n : ℤ) + (n : ℤ)).natAbs / 2 = n
          omega
      | negSucc n =>
          show (Int.negSucc n + ((n + 1 : ℕ) : ℤ)).natAbs / 2 = 0
          rw [Int.negSucc_eq]
          omega

/-- The order test on integers is primitive recursive. -/
theorem intLe_primrec : Primrec₂ (fun a b : ℤ => decide (a ≤ b)) :=
  (Primrec.eq.decide.comp (intToNat_primrec.comp (intSub_primrec.comp Primrec.fst Primrec.snd))
    (Primrec.const 0)).to₂.of_eq fun a b => by
      simp only [decide_eq_decide]
      omega

end SymPlGH.Algorithm.Language
