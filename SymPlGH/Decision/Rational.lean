/-
Provenance. Copied from the `undec-formal` repository at revision
`360b06e0919b7e9a910fdee5caebb34b2a02ad22`:
* `Undec/Recognition/ValueArithmetic.lean`, from the start of its namespace
  through `intDivNat_primrec`;
* `Undec/Recognition/RationalArithmetic.lean`, all declarations;
* `Undec/Recognition/ChargeSearch.lean`, only `pos_int_primrec` (made public).
Changes: module wrappers and project imports removed; namespace
`Undec.Recognition` renamed to `SymPlGH.Decision`; the attribute
`no_expose` dropped. The lemmas `ratNeg` through `ratDiv` are new.
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Primitive-recursive integer and rational arithmetic

Integer addition, multiplication, casts, absolute values and division by a
natural; rational normalization, numerator, denominator, addition,
multiplication, negation, subtraction, strict comparison, inverse and
division. `ratPrimcodable` encodes a rational by its reduced numerator and
positive denominator and agrees with Mathlib's encoding. Keep it a local
instance in each file that uses it.

Used for exact rational tests in the decision procedure, Lemmas 17.29 and 45.3.
-/

@[expose] public section

namespace SymPlGH.Decision

private def difference (a b : ℕ) : ℤ := (a : ℤ) - (b : ℤ)

private theorem encode_nonneg (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

private theorem encode_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

private theorem difference_primrec : Primrec₂ difference := by
  open Primrec in
  let encoded (ab : ℕ × ℕ) :=
    if ab.2 - ab.1 = 0 then 2 * (ab.1 - ab.2) else 2 * (ab.2 - ab.1 - 1) + 1
  have negative : Primrec fun ab : ℕ × ℕ => ab.2 - ab.1 := nat_sub.comp snd fst
  have code : Primrec encoded :=
    Primrec.ite (Primrec.eq.comp negative (const 0))
      (nat_mul.comp (const 2) (nat_sub.comp fst snd))
      (succ.comp (nat_mul.comp (const 2) (nat_sub.comp negative (const 1))))
  refine ((Primrec.ofNat ℤ).comp code).to₂.of_eq fun a b => ?_
  have heq : encoded (a, b) = Encodable.encode (difference a b) := by
    rw [show difference a b = Int.subNatNat a b from Int.subNatNat_eq_coe.symm]
    unfold Int.subNatNat encoded
    cases b - a with
    | zero => simp only [ite_true, encode_nonneg]
    | succ k => simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, encode_neg]
  rw [heq, Denumerable.ofNat_encode]

def Rational.intParts (x : ℤ) : ℕ × ℕ :=
  let code := Encodable.encode x
  if code % 2 = 0 then (code / 2, 0) else (0, code / 2 + 1)
open Rational

private theorem intParts_primrec : Primrec intParts := by
  open Primrec in
  have half : Primrec fun x : ℤ => Encodable.encode x / 2 := nat_div.comp Primrec.encode (const 2)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
    (half.pair (const 0)) ((const 0).pair (succ.comp half))

@[simp] theorem intParts_ofNat (n : ℕ) : intParts (Int.ofNat n) = (n, 0) := by
  have even : 2 * n % 2 = 0 := by omega
  have half : 2 * n / 2 = n := by omega
  simp only [intParts, encode_nonneg, even, ite_true, half]

@[simp] theorem intParts_negSucc (n : ℕ) : intParts (Int.negSucc n) = (0, n + 1) := by
  have odd : (2 * n + 1) % 2 ≠ 0 := by omega
  have half : (2 * n + 1) / 2 = n := by omega
  simp only [intParts, encode_neg, odd, ite_false, half]

private theorem intParts_correct (x : ℤ) : difference (intParts x).1 (intParts x).2 = x := by
  cases x with
  | ofNat n => rw [intParts_ofNat]; simp [difference]
  | negSucc n => rw [intParts_negSucc]; simp [difference, Int.negSucc_eq]

/-- Integer addition is primitive recursive (Lemma 45.3). -/
theorem intAdd_primrec : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have pos : Primrec fun a : ℤ => (intParts a).1 := fst.comp intParts_primrec
  have neg : Primrec fun a : ℤ => (intParts a).2 := snd.comp intParts_primrec
  refine (difference_primrec.comp (nat_add.comp (pos.comp fst) (pos.comp snd))
    (nat_add.comp (neg.comp fst) (neg.comp snd))).to₂.of_eq fun a b => ?_
  conv_rhs => rw [← intParts_correct a, ← intParts_correct b]
  simp only [difference, Nat.cast_add]
  ring

/-- Integer multiplication is primitive recursive (Lemma 45.3). -/
theorem intMul_primrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have pos : Primrec fun a : ℤ => (intParts a).1 := fst.comp intParts_primrec
  have neg : Primrec fun a : ℤ => (intParts a).2 := snd.comp intParts_primrec
  refine (difference_primrec.comp
    (nat_add.comp (nat_mul.comp (pos.comp fst) (pos.comp snd))
      (nat_mul.comp (neg.comp fst) (neg.comp snd)))
    (nat_add.comp (nat_mul.comp (pos.comp fst) (neg.comp snd))
      (nat_mul.comp (neg.comp fst) (pos.comp snd)))).to₂.of_eq fun a b => ?_
  conv_rhs => rw [← intParts_correct a, ← intParts_correct b]
  simp only [difference, Nat.cast_add, Nat.cast_mul]
  ring

/-- The cast `ℕ → ℤ` is primitive recursive (Lemma 45.3). -/
theorem intNatCast_primrec : Primrec (fun n : ℕ => (n : ℤ)) :=
  (difference_primrec.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp [difference]

/-- `Int.natAbs` is primitive recursive (Lemma 45.3). -/
theorem intNatAbs_primrec : Primrec Int.natAbs :=
  (Primrec.nat_add.comp (Primrec.fst.comp intParts_primrec) (Primrec.snd.comp intParts_primrec)).of_eq
    fun z => by
      cases z with
      | ofNat n => rw [intParts_ofNat]; exact Nat.add_zero n
      | negSucc n => rw [intParts_negSucc]; exact Nat.zero_add (n + 1)

/-- Euclidean division by a natural is primitive recursive with the given integer encoding. -/
theorem intDivNat_primrec : Primrec₂ (fun z : ℤ => fun d : ℕ => z / (d : ℤ)) := by
  open Primrec in
  let input := ℤ × ℕ
  have pos : Primrec (fun p : input => (intParts p.1).1) := fst.comp (intParts_primrec.comp fst)
  have neg : Primrec (fun p : input => (intParts p.1).2) := snd.comp (intParts_primrec.comp fst)
  have zeroDivisor : PrimrecPred (fun p : input => p.2 = 0) := Primrec.eq.comp snd (const 0)
  have positiveValue := intNatCast_primrec.comp (nat_div.comp pos snd)
  have negativeValue := difference_primrec.comp (const 0)
    (succ.comp (nat_div.comp (nat_sub.comp neg (const 1)) snd))
  have quotient := Primrec.ite zeroDivisor (const (0 : ℤ))
    (Primrec.ite (Primrec.eq.comp neg (const 0)) positiveValue negativeValue)
  refine quotient.to₂.of_eq fun z d => ?_
  cases d with
  | zero => simp
  | succ d =>
    cases z with
    | ofNat n =>
      simp only [intParts_ofNat, Nat.succ_ne_zero, ite_false, ite_true]
      rfl
    | negSucc n =>
      simp only [intParts_negSucc, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
      rw [Int.negSucc_ediv_ofNat_succ]
      simp [difference, Int.negSucc_eq]

private def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

private theorem euclidStep_primrec : Primrec euclidStep := by
  open Primrec in
  exact Primrec.ite (Primrec.eq.comp fst (const 0)) .id ((nat_mod.comp snd fst).pair fst)

private theorem euclid_zero (n b : ℕ) : (euclidStep^[n]) (0, b) = (0, b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem euclid_done (n a b : ℕ) (bound : a ≤ n) :
    (euclidStep^[n]) (a, b) = (0, a.gcd b) := by
  induction n generalizing a b with
  | zero =>
    have h : a = 0 := by omega
    subst a
    simp
  | succ n ih =>
    by_cases hz : a = 0
    · subst a
      simpa only [Nat.gcd_zero_left] using euclid_zero (n + 1) b
    · have smaller := Nat.mod_lt b (Nat.pos_of_ne_zero hz)
      rw [Function.iterate_succ_apply, euclidStep, ite_eq_right hz, Nat.gcd_rec a b]
      exact ih (b % a) a (by omega)

/-- The bounded Euclidean iteration computes the greatest common divisor. -/
theorem natGcd_primrec : Primrec₂ Nat.gcd := by
  open Primrec in
  have iter : Primrec (fun p : ℕ × ℕ => (euclidStep^[p.1]) p) :=
    nat_iterate fst .id (euclidStep_primrec.comp snd).to₂
  exact (snd.comp iter).to₂.of_eq fun a b => congrArg Prod.snd (euclid_done a a b le_rfl)

abbrev ReducedPair := {nd : ℤ × ℕ // 0 < nd.2 ∧ nd.1.natAbs.Coprime nd.2}

theorem reduced_primrec : PrimrecPred (fun nd : ℤ × ℕ => 0 < nd.2 ∧ nd.1.natAbs.Coprime nd.2) := by
  open Primrec in
  exact (nat_lt.comp (const 0) snd).and
    (Primrec.eq.comp (natGcd_primrec.comp (intNatAbs_primrec.comp fst) snd) (const 1))

instance : Primcodable ReducedPair := Primcodable.subtype reduced_primrec

def rationalPairs : ℚ ≃ ReducedPair where
  toFun a := ⟨(a.num, a.den), Nat.pos_of_ne_zero a.den_nz, a.reduced⟩
  invFun nd := ⟨nd.val.1, nd.val.2, Nat.ne_of_gt nd.property.1, nd.property.2⟩
  left_inv a := by cases a; rfl
  right_inv nd := by cases nd; rfl

/-- Use the raw reduced numerator and denominator, matching Mathlib's rational encoding. -/
@[instance_reducible] def ratPrimcodable : Primcodable ℚ :=
  Primcodable.ofEquiv ReducedPair rationalPairs

local instance : Primcodable ℚ := ratPrimcodable

private theorem rawPair_primrec : Primrec (fun a : ℚ => (a.num, a.den)) :=
  (Primrec.subtypeVal (hp := reduced_primrec)).comp (Primrec.of_equiv (e := rationalPairs))

/-- The reduced numerator is primitive recursive (Lemma 45.3). -/
theorem ratNum_primrec : Primrec Rat.num := Primrec.fst.comp rawPair_primrec

/-- The reduced denominator is primitive recursive (Lemma 45.3). -/
theorem ratDen_primrec : Primrec Rat.den := Primrec.snd.comp rawPair_primrec

/-- Forming and reducing a rational fraction is primitive recursive. -/
theorem mkRat_primrec : Primrec₂ mkRat := by
  open Primrec in
  let Input := ℤ × ℕ
  have divisor : Primrec fun p : Input => p.2.gcd p.1.natAbs := natGcd_primrec.comp snd (intNatAbs_primrec.comp fst)
  let zeroDenominator : PrimrecPred (fun p : Input => p.2 = 0) := Primrec.eq.comp snd (const 0)
  have num := Primrec.ite zeroDenominator (const (0 : ℤ)) (intDivNat_primrec.comp fst divisor)
  have den := Primrec.ite zeroDenominator (const 1) (nat_div.comp snd divisor)
  have coords : Primrec (fun p : Input => (rationalPairs (mkRat p.1 p.2)).val) :=
    (num.pair den).of_eq fun p => by
      change _ = ((mkRat p.1 p.2).num, (mkRat p.1 p.2).den)
      rw [Rat.num_mkRat, Rat.den_mkRat]
  have reduced : Primrec (fun p : Input => rationalPairs (mkRat p.1 p.2)) :=
    (Primrec.subtypeVal_iff (hp := reduced_primrec)).mp coords
  exact ((Primrec.of_equiv_symm (e := rationalPairs)).comp reduced).to₂.of_eq
    (fun a b => rationalPairs.symm_apply_apply _)

/-- Rational addition is primitive recursive (Lemma 45.3). -/
theorem ratAdd_primrec : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  open Primrec in
  let Input := ℚ × ℚ
  have first : Primrec (fun p : Input => p.1.num * (p.2.den : ℤ)) :=
    intMul_primrec.comp (ratNum_primrec.comp fst) (intNatCast_primrec.comp (ratDen_primrec.comp snd))
  have second : Primrec (fun p : Input => p.2.num * (p.1.den : ℤ)) :=
    intMul_primrec.comp (ratNum_primrec.comp snd) (intNatCast_primrec.comp (ratDen_primrec.comp fst))
  have den : Primrec (fun p : Input => p.1.den * p.2.den) :=
    nat_mul.comp (ratDen_primrec.comp fst) (ratDen_primrec.comp snd)
  exact (mkRat_primrec.comp (intAdd_primrec.comp first second) den).to₂.of_eq
    (fun a b => (Rat.add_def' a b).symm)

/-- Rational multiplication is primitive recursive (Lemma 45.3). -/
theorem ratMul_primrec : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  open Primrec in
  let Input := ℚ × ℚ
  have num : Primrec (fun p : Input => p.1.num * p.2.num) :=
    intMul_primrec.comp (ratNum_primrec.comp fst) (ratNum_primrec.comp snd)
  have den : Primrec (fun p : Input => p.1.den * p.2.den) :=
    nat_mul.comp (ratDen_primrec.comp fst) (ratDen_primrec.comp snd)
  exact (mkRat_primrec.comp num den).to₂.of_eq (fun a b => (Rat.mul_def' a b).symm)

open Primrec

end SymPlGH.Decision
