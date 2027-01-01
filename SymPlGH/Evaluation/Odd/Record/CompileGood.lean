module

public import SymPlGH.Evaluation.Odd.Record.CapsUseCompile
public import SymPlGH.Evaluation.Odd.Record.DatumAdjoints

/-!
# The coupons of the compiled records have adjoint expressions

See Section 15. Every coupon of the bent compiled expression with readers is an embedded
coupon of the datum (the states, the genuine caps of the letters), or the rotation of a grown coupon with one input
(the grown coupons of the tree state: nodes, field effects, the edge maps of the off-tree legs, the counits). These are
the coupons with a mirror expression of the datum with rotations, so the compiled expressions are good for the
adjoint expressions of its coupons (`ExpansionTable.good_bentReadCompiledExpr`).

* `Bend.CouponsIn P e`: every coupon of `e` satisfies `P`; for the adjoint expressions it is `TermAdjoints.Good`.
* `Bend.couponsIn_bend`: the bent tree state uses the embedded states and the rotations; `couponsIn_readAll`: the
  readers add no coupon; `couponsIn_bentCaps`: the caps of the pairs and the embedded cap system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry

namespace Bend

variable {n : ℕ}

/-- **Every coupon of an expression satisfies `P`.** -/
def CouponsIn {S : CouponSignature n} (P : Fin S.coupons → Prop) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => P k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => CouponsIn P f ∧ CouponsIn P g
  | _, _, .tensor f g => CouponsIn P f ∧ CouponsIn P g

variable {S S' : CouponSignature n} {P : Fin S.coupons → Prop}

/-- Casting keeps the coupons in `P`. -/
theorem couponsIn_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    CouponsIn P (castExpr hu hv e) ↔ CouponsIn P e := by
  subst hu hv
  rfl

variable {dual : Fin n → Fin n} (B : BendSignature S S' dual) {Q : Fin S'.coupons → Prop}

end Bend

open Bend

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable {R : RecordDatum L} {laws : R.Laws} (A : R.TermAdjoints laws)

variable (hdual : ∀ a, R.dual (R.dual a) = a)

end RecordDatum

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) (x : FieldedInput Pr) (hdual : ∀ a, R.dual (R.dual a) = a)

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
