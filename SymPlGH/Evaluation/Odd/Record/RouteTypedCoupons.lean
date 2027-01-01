module

public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# The typed coupons of the route as the coupons of a datum of the typed names

Lemma 15.23 (the coupons of the expression), read in the labelled frame of Lemma 13.25 (the rectangular completion with
a prescribed right end): the coupons of the typed datum are every coupon of the untyped datum of the route at every
right lift, on the canonical letters of the names and typed from that right lift, and the retypings of the letters
between any two lifts.

* `TypedCouponsOf`: the coupons of a datum of the typed names are the typed coupons of an untyped datum, numbered by
  `typedCouponNumbering`.
* `TypedCouponsOf.num`, `TypedCouponsOf.num_spec`, `TypedCouponsOf.lift`, `TypedCouponsOf.retype`: such a datum has
  every untyped coupon at every right lift and every retyping among its coupons (the hypotheses `hlift` and `hret` of
  the lifted terms of the route).
* `typedCouponsOf_typedDatum`: the typed datum built with the typed coupons of an untyped datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedCoupons

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}

/-- **The coupons of a datum of the typed names are the typed coupons of an untyped datum** (Lemma 13.25): every
untyped coupon at every right lift, its words on the canonical letters typed from that right lift, and the retyping of
every orientation of every name between any two lifts, numbered by `typedCouponNumbering`. -/
structure TypedCouponsOf (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf))
    (s : Letter → Equiv.Perm R) (C₀ : EvenDatumCore K' e names dimOf) : Prop where
  coupons : Fintype.card (TypedCoupon R C₀.coupons names) = C.coupons
  words : ∀ k, C.couponWords (Fin.cast coupons k) =
    typedCouponWords s C₀.couponWords (typedCouponNumbering R C₀.coupons names k)
  table : ∀ k, C.couponTable (Fin.cast coupons k) =
    typedCouponTable C₀.couponTable (typedCouponNumbering R C₀.coupons names k)

namespace TypedCouponsOf

variable {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {s : Letter → Equiv.Perm R}
  {C₀ : EvenDatumCore K' e names dimOf} (H : TypedCouponsOf C s C₀)

/-- The coupon of the datum at a typed coupon. -/
def num (c : TypedCoupon R C₀.coupons names) : Fin C.coupons :=
  Fin.cast H.coupons ((typedCouponNumbering R C₀.coupons names).symm c)

/-- The coupon of the datum at a typed coupon has its words and entries. -/
theorem num_spec (c : TypedCoupon R C₀.coupons names) :
    C.couponWords (H.num c) = typedCouponWords s C₀.couponWords c ∧
      C.couponTable (H.num c) = typedCouponTable C₀.couponTable c := by
  refine ⟨?_, ?_⟩
  · rw [num, H.words, Equiv.apply_symm_apply]
  · rw [num, H.table, Equiv.apply_symm_apply]

include H in
/-- **Every untyped coupon at every right lift is a coupon of the datum** (the hypothesis `hlift` of the lifted terms of
the route). -/
theorem lift (k : Fin C₀.coupons) (ρ : Equiv.Perm R) : ∃ c : Fin C.coupons,
    C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
        ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
      typedWord s ((C₀.couponWords k).2.map (canonLetter names))
        ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
    C.couponTable c = C₀.couponTable k :=
  typedCoupons_lift C s C₀ H.num H.num_spec k ρ

include H in
/-- **Every retyping of a letter is a coupon of the datum** (the hypothesis `hret` of the lifted terms of the
route). -/
theorem retype (j : Fin (2 * names.length)) (l l' : Equiv.Perm R) : ∃ c : Fin C.coupons,
    C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
    C.couponTable c = fun o i => if o = i then 1 else 0 :=
  typedCoupons_retype C s C₀.couponWords C₀.couponTable H.num H.num_spec j l l'

end TypedCouponsOf

variable {F₀ : CodeFamily EntranceCode} (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R)
  (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n)) (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v)) (Aact : RangeActuals Rs)

/-- **The typed datum built with the typed coupons of an untyped datum** has them as its coupons. -/
theorem typedCouponsOf_typedDatum (s : Letter → Equiv.Perm R) (C₀ : EvenDatumCore K' e names dimOf) :
    TypedCouponsOf (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic (Fintype.card (TypedCoupon R C₀.coupons names))
      (fun c => typedCouponWords s C₀.couponWords (typedCouponNumbering R C₀.coupons names c))
      (fun c => typedCouponTable C₀.couponTable (typedCouponNumbering R C₀.coupons names c)) C₀.table_algebraic
      Aact) s C₀ where
  coupons := rfl
  words _ := rfl
  table _ := rfl

end TypedCoupons

end SymPlGH.Record.Direct
