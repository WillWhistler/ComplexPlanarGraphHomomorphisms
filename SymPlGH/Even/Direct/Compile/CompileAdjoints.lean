module

public import SymPlGH.Even.Direct.Compile.CompileNodeExpr
/-!
# The adjoint coupons of the signature

Lemma 14.20 completed by Lemma 13.25, and Lemma 14.37 (at a composition the entry conjugates the
child scalar at an adjoint). The adjoints of the children of owners are expanded at compile time
into the adjoint coupons of the signature; the entry reads which coupon is the adjoint of which
(`NodeAdjoints.adjointOf`), with the law that the matrix of the adjoint coupon is the conjugate
transpose of the matrix of the coupon (`NodeAdjoints.law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The adjoint coupons of the signature** (Lemmas 13.25, 14.20 and 14.37): `adjointOf k = some k'`
when `k'` is the adjoint of `k`, its matrix the conjugate transpose of that of `k` (read on index lists
through `MapRep`). -/
structure NodeAdjoints where
  adjointOf : Fin R.signature.coupons → Option (Fin R.signature.coupons)
  law : ∀ k k', adjointOf k = some k' → R.signature.input k' = R.signature.output k ∧
    R.signature.output k' = R.signature.input k ∧
    ∃ G : List ℕ → List ℕ → L.K,
      MapRep R.letterDim R.signatureMat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k) G ∧
      MapRep R.letterDim R.signatureMat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k')
        fun o i => R.conj (G i o)

end SymPlGH.Record.Direct
