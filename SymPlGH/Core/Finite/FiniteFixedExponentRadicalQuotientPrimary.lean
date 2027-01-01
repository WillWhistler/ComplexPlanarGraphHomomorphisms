module

public import SymPlGH.Core.Finite.FinitePrimaryNondegenerateRestriction
public import SymPlGH.Core.Finite.FinitePrimaryQuadraticSumFactor
public import SymPlGH.Core.Finite.FiniteGroupQuadraticRadicalQuotient

/-!
# Fixed exponent on a radical quotient

The radical quotient of a group killed by the fixed source exponent
is killed by that same exponent. This lets the canonical primary
product and exact primary-sum factorization run on the nondegenerate
quotient without changing the coefficient field or exponent bound.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- Every quotient of an `e`-killed additive group is itself
`e`-killed. -/
theorem fixedExponent_quotient_killed
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (hkill : ∀ x : A, e • x = 0)
    (R : AddSubgroup A) :
    ∀ c : A ⧸ R, e • c = 0 := by
  intro c
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective R c
  rw [← map_nsmul]
  simp [hkill a]

/-- A circle phase obeys the quadratic polarization identity as an
exact equality in the complex coefficient field. -/
theorem circlePhase_mul_complexPolar
    {A : Type*} [AddCommGroup A]
    (q : A → Circle) (x y : A) :
    (q (x + y) : ℂ) =
      (q x : ℂ) * (q y : ℂ) *
        ((groupPolar q x y : Circle) : ℂ) := by
  have h : q (x + y) =
      q x * q y * groupPolar q x y := by
    simp [groupPolar]
  simpa only [Circle.coe_mul] using
    congrArg (fun z : Circle => (z : ℂ)) h

/-- After a trivial radical-character test, the exact quotient phase
retains the original fixed exponent, the radical-cardinality scalar,
and nondegeneracy on every canonical primary component. -/
theorem fixedExponent_radical_quotient_primary_data
    {A : Type*} [AddCommGroup A] [Fintype A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    [Fintype (A ⧸ groupQuadraticRadical q hqzero hleft)]
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    ∃ qbar : A ⧸ groupQuadraticRadical q hqzero hleft → Circle,
      ∃ _hbarzero : qbar 0 = 1,
      ∃ _hbarleft : ∀ x y z,
          groupPolar qbar (x + y) z =
            groupPolar qbar x z * groupPolar qbar y z,
        (∀ x y z,
          groupPolar qbar x (y + z) =
            groupPolar qbar x y * groupPolar qbar x z) ∧
        (∀ a : A,
          qbar ((QuotientAddGroup.mk'
            (groupQuadraticRadical q hqzero hleft)) a) = q a) ∧
        (∀ c : A ⧸ groupQuadraticRadical q hqzero hleft,
          e • c = 0) ∧
        (∀ p : e.primeFactors,
          ∀ v : AddCommGroup.primaryComponent
              (A ⧸ groupQuadraticRadical q hqzero hleft) p.val,
            (∀ w : AddCommGroup.primaryComponent
                (A ⧸ groupQuadraticRadical q hqzero hleft) p.val,
              groupPolar qbar v.val w.val = 1) → v = 0) ∧
        (∑ a : A, (q a : ℂ)) =
          (Nat.card (groupQuadraticRadical q hqzero hleft) : ℂ) *
            ∑ c, (qbar c : ℂ) := by
  classical
  let R := groupQuadraticRadical q hqzero hleft
  letI : Fintype R := Fintype.ofFinite _
  obtain ⟨qbar, hdesc, hsum⟩ :=
    groupQuadraticSum_eq_radical_card_mul_quotient
      q hqzero hleft htrivial
  obtain ⟨hbarzero, hbarleft, hbarright⟩ :=
    groupQuotient_phase_quadratic R q hqzero
      hleft hright qbar hdesc
  have hrad :
      groupQuadraticRadical qbar hbarzero hbarleft = ⊥ :=
    groupQuadraticRadical_quotient_eq_bot
      q hqzero hleft qbar hdesc hbarzero hbarleft
  have hkillQuotient : ∀ c : A ⧸ R, e • c = 0 :=
    fixedExponent_quotient_killed e hkill R
  have hbarZeroLeft (v : A ⧸ R) :
      groupPolar qbar 0 v = 1 := by
    simp [groupPolar, hbarzero]
  have hbarZeroRight (u : A ⧸ R) :
      groupPolar qbar u 0 = 1 := by
    simp [groupPolar, hbarzero]
  have hsmulLeft (k : ℕ) (u v : A ⧸ R) :
      groupPolar qbar (k • u) v =
        groupPolar qbar u v ^ k := by
    induction k with
    | zero => simpa using hbarZeroLeft v
    | succ k ih =>
        rw [succ_nsmul, hbarleft, ih, pow_succ]
  have hsmulRight (k : ℕ) (u v : A ⧸ R) :
      groupPolar qbar u (k • v) =
        groupPolar qbar u v ^ k := by
    induction k with
    | zero => simpa using hbarZeroRight u
    | succ k ih =>
        rw [succ_nsmul, hbarright, ih, pow_succ]
  have hdetect (v : A ⧸ R)
      (hv : ∀ w : A ⧸ R,
        groupPolar qbar v w = 1) : v = 0 := by
    have hvRad :
        v ∈ groupQuadraticRadical qbar hbarzero hbarleft := hv
    rw [hrad] at hvRad
    exact hvRad
  refine ⟨qbar, hbarzero, hbarleft, hbarright,
    hdesc, hkillQuotient, ?_, ?_⟩
  · intro p
    exact fixedExponent_primary_component_nondegenerate
      e he hkillQuotient (groupPolar qbar)
      hbarZeroLeft hbarZeroRight hbarright
      hsmulLeft hsmulRight hdetect p
  · simpa only [R, Nat.card_eq_fintype_card] using hsum

/-- The successful radical-character branch is exactly its radical
cardinality times the product of the full primary-component sums. -/
theorem fixedExponent_radical_quotient_primary_sum
    {A : Type*} [AddCommGroup A] [Fintype A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    [Fintype (A ⧸ groupQuadraticRadical q hqzero hleft)]
    [∀ p : e.primeFactors,
      Fintype (AddCommGroup.primaryComponent
        (A ⧸ groupQuadraticRadical q hqzero hleft) p.val)]
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    ∃ qbar : A ⧸ groupQuadraticRadical q hqzero hleft → Circle,
      (∀ a : A,
        qbar ((QuotientAddGroup.mk'
          (groupQuadraticRadical q hqzero hleft)) a) = q a) ∧
      (∀ p : e.primeFactors,
        ∀ v : AddCommGroup.primaryComponent
            (A ⧸ groupQuadraticRadical q hqzero hleft) p.val,
          (∀ w : AddCommGroup.primaryComponent
              (A ⧸ groupQuadraticRadical q hqzero hleft) p.val,
            groupPolar qbar v.val w.val = 1) → v = 0) ∧
      (∑ a : A, (q a : ℂ)) =
        (Nat.card (groupQuadraticRadical q hqzero hleft) : ℂ) *
          ∏ p : e.primeFactors,
            ∑ c : AddCommGroup.primaryComponent
                (A ⧸ groupQuadraticRadical q hqzero hleft) p.val,
              (qbar c.val : ℂ) := by
  classical
  let R := groupQuadraticRadical q hqzero hleft
  obtain ⟨qbar, hbarzero, hbarleft, hbarright,
      hdesc, hkillQuotient, hprimary, hsum⟩ :=
    fixedExponent_radical_quotient_primary_data
      e he hkill q hqzero hleft hright htrivial
  let pairing : (A ⧸ R) → (A ⧸ R) → ℂ :=
    fun x y => ((groupPolar qbar x y : Circle) : ℂ)
  have hphaseZero : (qbar (0 : A ⧸ R) : ℂ) = 1 := by
    exact congrArg (fun z : Circle => (z : ℂ)) hbarzero
  have hquadratic (x y : A ⧸ R) :
      (qbar (x + y) : ℂ) =
        (qbar x : ℂ) * (qbar y : ℂ) * pairing x y :=
    circlePhase_mul_complexPolar qbar x y
  have hzeroLeft (v : A ⧸ R) : pairing 0 v = 1 := by
    simp [pairing, groupPolar, hbarzero]
  have hzeroRight (u : A ⧸ R) : pairing u 0 = 1 := by
    simp [pairing, groupPolar, hbarzero]
  have haddLeft (x y z : A ⧸ R) :
      pairing (x + y) z = pairing x z * pairing y z := by
    simpa only [pairing, Circle.coe_mul] using
      congrArg (fun c : Circle => (c : ℂ))
        (hbarleft x y z)
  have haddRight (x y z : A ⧸ R) :
      pairing x (y + z) = pairing x y * pairing x z := by
    simpa only [pairing, Circle.coe_mul] using
      congrArg (fun c : Circle => (c : ℂ))
        (hbarright x y z)
  have hsmulLeft (k : ℕ) (u v : A ⧸ R) :
      pairing (k • u) v = pairing u v ^ k := by
    induction k with
    | zero => simpa using hzeroLeft v
    | succ k ih =>
        rw [succ_nsmul, haddLeft, ih, pow_succ]
  have hsmulRight (k : ℕ) (u v : A ⧸ R) :
      pairing u (k • v) = pairing u v ^ k := by
    induction k with
    | zero => simpa using hzeroRight u
    | succ k ih =>
        rw [succ_nsmul, haddRight, ih, pow_succ]
  have hfactor :=
    fixedExponent_quadratic_sum_primary_factor
      e he hkillQuotient
      (fun x : A ⧸ R => (qbar x : ℂ)) pairing
      hphaseZero hquadratic hzeroLeft hzeroRight
      haddRight hsmulLeft hsmulRight
  refine ⟨qbar, hdesc, hprimary, ?_⟩
  calc
    (∑ a : A, (q a : ℂ)) =
        (Nat.card R : ℂ) *
          ∑ c : A ⧸ R, (qbar c : ℂ) := hsum
    _ = (Nat.card R : ℂ) *
          ∏ p : e.primeFactors,
            ∑ c : AddCommGroup.primaryComponent
                (A ⧸ R) p.val,
              (qbar c.val : ℂ) := by rw [hfactor]

end SymPlGH.Core
