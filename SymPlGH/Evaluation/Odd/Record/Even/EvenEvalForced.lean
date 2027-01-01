module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWords
public import SymPlGH.Even.Direct.RecordIdentify

/-!
# The rows of a forced expression are read from its value

Lemmas 13.27 and 14.24 (natural coupons carry only the identity
list) and Lemma 13.19 (the completion `c_V^{-1} (f ⊗ I) c_Y` of a plain map). An expression
whose coupons are natural and which has no reader (`Forced`) has, at its consistent labelling, the
value at the unit of the completion of its plain value (`unitOf_forced`). Rows depend on the value at
the unit only. So two forced expressions with the same plain value have the same full rows at every
twist, input selected word and column (`fullRowOf_forced_congr`). The tables of list `1` and the
genuine cups and caps of words are therefore evaluated from value laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Forced OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The value at the unit of the reference tree of an expression is the completion of its value. -/
theorem atUnit_refValue {u v : List (Fin R.letters)} (e : OExpr R.signature u v) :
    atUnit (R.regAlgebra laws) (Expr.refValue (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat e) =
      conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
        (Expr.value R.letterDim R.signatureMat e) := by
  rw [Expr.refValue_eq_completion, completion_eq_leftExtend, atUnit_leftExtend]

/-- **The value at the unit of a forced expression** at its consistent labelling is the completion of
its plain value (Lemmas 13.19, 13.25 and 14.24)Lemmas -/
theorem unitOf_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), Forced R laws e → R.ConsistentNode laws e ℓ →
      R.unitOf laws e ℓ = conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
        (Expr.value R.letterDim R.signatureMat e)
  | _, _, .coupon k, g, hF, hc => by
      have hg : g = 1 := hc hF
      have tw : R.Twisted laws 1 (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
          (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)) := by
        intro x
        rw [laws.slotAction_one, Matrix.one_mulVec]
        exact hF x
      change atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g)
        (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.signature.input k))
          (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k))) = _
      rw [completion_eq_leftExtend, R.atUnit_resolve_twisted tw g, ite_eq_left_iff.mpr (fun h => absurd hg.symm h)]
      rfl
  | _, _, .id w, g, _, hc => by
      rw [R.unitOf_id laws w g hc]
      change 1 = conjugate _ _ 1
      rw [conjugate_one]
  | _, _, .read _, _, hF, _ => hF.elim
  | _, _, .comp f g, ℓ, hF, hc => by
      rw [R.unitOf_comp laws f g ℓ hc, unitOf_forced g ℓ.2.2 hF.2 hc.2.1, unitOf_forced f ℓ.2.1 hF.1 hc.1,
        ← conjugate_mul]
      rfl
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ, hF, hc => by
      rw [R.unitOf_tensor laws f g ℓ hc]
      have hf : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) =
          atUnit (R.regAlgebra laws) (Expr.refValue (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat f) := by
        rw [atUnit_refValue]
        exact unitOf_forced f ℓ.2.1 hF.1 hc.1
      have hg : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) =
          atUnit (R.regAlgebra laws) (Expr.refValue (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat g) := by
        rw [atUnit_refValue]
        exact unitOf_forced g ℓ.2.2 hF.2 hc.2.1
      rw [tensorConj_eq, hf, hg, ← tensorConj_eq, ← atUnit_refValue (laws := laws)]
      change _ = atUnit (R.regAlgebra laws) ((tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (Expr.refValue (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat f)
        (Expr.refValue (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat g)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')))
      rw [tensorNode, R.leftExtend_submatrix laws, atUnit_leftExtend]

/-- Two forced expressions with the same plain value have the same value at the unit. -/
theorem unitOf_eq_of_value {u v : List (Fin R.letters)} {e e' : OExpr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e} {ℓ' : Expr.Labels R.Perms R.readerCount e'}
    (hF : Forced R laws e) (hF' : Forced R laws e') (hc : R.ConsistentNode laws e ℓ)
    (hc' : R.ConsistentNode laws e' ℓ')
    (hv : Expr.value R.letterDim R.signatureMat e = Expr.value R.letterDim R.signatureMat e') :
    R.unitOf laws e ℓ = R.unitOf laws e' ℓ' := by
  rw [unitOf_forced e ℓ hF hc, unitOf_forced e' ℓ' hF' hc', hv]

end SymPlGH.Evaluation.Odd.Record
