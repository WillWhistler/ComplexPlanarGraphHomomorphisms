module

public import SymPlGH.Even.Direct.TransportSel
public import SymPlGH.Even.Direct.Compile.CompileCupNatural

/-!
# The hypothesis `couponSel` of the evaluator at a transport coupon

Lemmas 14.24 and 14.34, with
Lemmas 13.19 and 13.25. A coupon of the signature whose matrix passes the reference
(`c_V (I ⊗ f) = (f ⊗ I) c_Y`) is natural and has the value `I ⊗ f` at the unit
(`conjugate_eq_of_passes`, `unitOf_coupon_natural`); at a transport `x M → N x` with the two reader
squares of `TransportSel` it keeps the selected parts from an input selected word to `swapSel`
(`couponSel_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map passing the reference has the value `I ⊗ f` at the unit** (Lemma 13.19:
`c_V^{-1} (f ⊗ I) c_Y = I ⊗ f` when `c_V (I ⊗ f) = (f ⊗ I) c_Y`). -/
theorem conjugate_eq_of_passes (laws : R.Laws) {u v : List (Fin R.letters)}
    {f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K} (hf : PassesReference u v f) :
    conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f := by
  rw [conjugate, Matrix.mul_assoc, ← passesReference_matrix laws hf, ← Matrix.mul_assoc,
    (wordPassage (R.refPassage laws) v).cinv_c, Matrix.one_mul]

/-- **The value at the unit of a natural coupon** at its consistent label (Lemmas 13.19, 13.25 and 14.24):
the completion of its matrix. -/
theorem unitOf_coupon_natural (laws : R.Laws) (k : Fin R.signature.coupons) (hk : R.NaturalCoupon laws k)
    (g : R.Perms) (hc : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) :
    R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g =
      conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
        (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k) := by
  have hg : g = 1 := hc hk
  have tw : R.Twisted laws 1 (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
      (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)) := by
    intro x
    rw [laws.slotAction_one, Matrix.one_mulVec]
    exact hk x
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g)
    (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.signature.input k))
      (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k))) = _
  rw [completion_eq_leftExtend, R.atUnit_resolve_twisted tw g, ite_eq_left_iff.mpr (fun h => absurd hg.symm h)]

end SymPlGH.Record.Direct
