module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.Consistency

/-!
# The resolutions at the nodes of a term (Lemma 13.27)

Lemma 13.27 (rule 1: `π_g π_h^* = [g = h] I`; a natural leaf therefore uses only the identity list),
Lemma 13.27 (at a complete assignment the vertex maps are read through the slot lines `L_g`, the coupon
at a leaf needing no naturality).

* `resolve_resolution_twisted`: **a left-linear map twisted by `α_h`, resolved at the list `g`, is the map itself when
  `g = h` and zero otherwise**. Its value at the unit carries `b` to `α_h(b)`, so the map is `a ⊗ b ↦ a α_h(b)` followed
  by its value at the unit, that is, it factors through `π_h = m (I ⊗ α_h)`, and `π_h π_g^* π_g = [g = h] π_g`.
* `termOf_read_eq`, `termOf_coupon_natural`: the read nodes and the natural coupons use only the identity list: their
  terms are the opened reader and the completed coupon at the label `1`, and zero at every other label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A left-linear map twisted by `α_h`, resolved at the list `g`, is itself when `g = h` and zero otherwise**
(Lemma 13.27, rule 1: `π_g π_h^* = [g = h] I`; Lemma 13.27): the map factors through `π_h`. -/
theorem resolve_resolution_twisted (g h : R.Perms) {u v : List (Fin R.letters)} {X : R.OMap u v}
    (hL : R.LeftLinear X) (ht : R.Twisted laws h (atUnit (R.regAlgebra laws) X)) :
    Expr.resolve (R.resolution g) X = if g = h then X else 0 := by
  have hM : R.LeftLinear (Expr.resolve (R.resolution g) X) :=
    leftLinear_resolve hL (fun x => R.resolution_leftE laws g x)
  have hX : X = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) X) := R.eq_leftExtend_atUnit laws hL
  have hres : atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g) X) =
      if h = g then atUnit (R.regAlgebra laws) X else 0 := by
    have e := R.atUnit_resolve_twisted ht g
    rwa [← hX] at e
  rw [R.eq_leftExtend_atUnit laws hM, hres]
  by_cases hgh : g = h
  · subst hgh
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact hX.symm
  · have hhg : ¬ h = g := fun e => hgh e.symm
    rw [ite_eq_right hhg, ite_eq_right hgh]
    exact R.leftExtend_zero laws

/-- **A read node uses only the identity list** (Lemma 13.27): its term is the opened reader at the label
`1` and zero at the others. -/
theorem termOf_read_eq (a : Fin R.letters) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.read (S := R.signature) a)) :
    R.termOf laws (Expr.read a) ℓ = if ℓ.1 = 1 then oreader laws a ℓ.2 else 0 := by
  change Expr.resolve (R.resolution ℓ.1) (oreader laws a ℓ.2) = _
  refine resolve_resolution_twisted laws ℓ.1 1 (R.leftLinear_leftExtend laws _) ?_
  rw [oreader, atUnit_leftExtend]
  exact R.wordReader_twisted laws a ℓ.2

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
