module

public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Even.Direct.Core.CoreFactsTransport

/-!
# The enlarged form along a map of coupon signatures

Lemma 14.37 (the enlarged recursion form of the tree of an island core).

The labels of the coupons of an expression are unchanged when its coupons are mapped into a larger signature with the
same input and output words, and a decoder is mapped to the decoder of the image coupon (`decoderExpr_mapSigC`). So an
expression in the enlarged form is mapped to an expression in the enlarged form (`EnlargedC.mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} {emb : Fin S.coupons → Fin S'.coupons}
  (hin : ∀ k, S'.input (emb k) = S.input k) (hout : ∀ k, S'.output (emb k) = S.output k)

include hin hout in
/-- **A decoder is mapped to the decoder of the image coupon** when the map keeps the input and output words. -/
theorem decoderExpr_mapSigC (k : Fin S.coupons) (r : ℕ) :
    CExpr.mapSig emb (decoderExpr k r : CExpr S) = decoderExpr (emb k) r :=
  SymPlGH.Record.Direct.decoderExpr_mapSig emb hin hout k r

include hin hout in
/-- **An expression in the enlarged form is mapped to an expression in the enlarged form** (Lemma 14.37) along a map of
coupon signatures keeping the input and output words. -/
theorem EnlargedC.mapSig {localL stripL leafL : ℕ → Bool} {U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) : EnlargedC localL stripL leafL (CExpr.mapSig emb U) := by
  induction hU with
  | node hl _ ih => exact .node hl ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hl _ ih => exact .strip hl ih
  | leaf hl => exact .leaf hl
  | decLeaf hl =>
      simp only [CExpr.mapSig, decoderExpr_mapSigC hin hout]
      exact .decLeaf hl

end MapSig

end SymPlGH.Evaluation.Odd.Record
