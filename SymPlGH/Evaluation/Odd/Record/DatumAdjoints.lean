module

public import SymPlGH.Evaluation.Odd.Record.WordBends
public import SymPlGH.Evaluation.Odd.Record.BendMirror
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue

@[expose] public section

attribute [local simp] Function.swap

/-!
# Adjoint expressions of the coupons of the record datum with rotations

Section 13, Theorem 15.20 and Lemma 15.23. A record datum closed under the planar
reflection, with the snake identities and genuine cups and caps (the coordinate pairings), gives every good
coupon of its datum with rotations an expression with the adjoint value (`bendValueAdjoint`): the mirror
expression of the coupon (`Mirror.bendExprMirror`), its outputs bent to inputs by the genuine word cups and
caps (`Bend.bendAdj`). Hence the adjoint expressions of the coupons (`bendTermAdjoints`), and with them the
adjoint expression of every good expression (`termX_adjExpr`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hdual : ∀ a, R.dual (R.dual a) = a)
  (M : R.Mirror) (hS : R.Snake)

/-- **Genuine cups and caps**: the coordinate pairings. -/
structure GenuineCupsCaps (R : RecordDatum L) (hdim : ∀ a, R.letterDim (R.dual a) = R.letterDim a) : Prop where
  cup : ∀ a (x : Fin (R.letterDim a)) (y : Fin (R.letterDim (R.dual a))),
    R.cup a (x, (y, ())) () = if Fin.cast (hdim a) y = x then 1 else 0
  cap : ∀ a (y : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
    R.cap a () (y, (x, ())) = if Fin.cast (hdim a) y = x then 1 else 0

variable {hdual M}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
