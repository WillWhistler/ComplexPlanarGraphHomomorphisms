module

public import SymPlGH.Even.Direct.CatalogueTables
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints

/-!
# The occurrences of the catalogue represent the table coupons

Lemma 14.34 (an occurrence `f` of kind F is a coupon of the expression with
the entries of its table coupon), Lemma 14.22.

Over the even record datum whose coupons are those of a catalogue (`C.coupons = cat.coupons`, the words and
entries of the `k`-th coupon those of the `k`-th key), the coupon of an occurrence key `occ l u v` whose entries
are those of the table label `l` between `u` and `v` has the input word `u`, the output word `v`, and the table
coupon as value (`occOf_rep`). This is the occurrence half of the data of `nodeRep_nodeExpr` (`occRep` inside a
recipe, `occNodeRep` at a coupon node, the latter with `u = []`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {L : ExactFieldPresentation} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding names dimOf) {f : ℂ → L.K} {conj : L.K →+* L.K}
  (cat : Catalogue L.K) (hc : cat.coupons = C.coupons)

/-- The datum coupon of the `k`-th key of the catalogue. -/
def catIdx (k : Fin cat.coupons) : Fin (C.datum f conj).signature.coupons := C.tableCoupon f conj (Fin.cast hc k)

/-- The datum coupon of the `k`-th key has index `k`. -/
theorem catIdx_val (k : Fin cat.coupons) : (C.catIdx (f := f) (conj := conj) cat hc k).val = k.val := rfl

variable (hW : ∀ k, C.couponWords (Fin.cast hc k) = cat.couponWords k)
  (hT : ∀ k, C.couponTable (Fin.cast hc k) = cat.couponTable k)

include hW hT in
/-- **An occurrence of the catalogue represents its table coupon** (Lemma 14.34): if the key `occ l u v` has the words
`(u, v)` and the entries `G`, its datum coupon has input `u`, output `v` and value `G`. -/
theorem occOf_rep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) {l : ℕ} {u v : Word}
    {k : Fin cat.coupons} (hk : cat.occOf l u v = some k) (G : List ℕ → List ℕ → L.K)
    (words : cat.words (CouponKey.occ l u v) = (u, v)) (table : cat.table (CouponKey.occ l u v) = G) :
    (C.datum f conj).signature.input (C.catIdx (f := f) (conj := conj) cat hc k) = u.map C.lo ∧
      (C.datum f conj).signature.output (C.catIdx (f := f) (conj := conj) cat hc k) = v.map C.lo ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.catIdx (f := f) (conj := conj) cat hc k)) G := by
  have key := cat.occOf_eq_some hk
  have hw : C.couponWords (Fin.cast hc k) = (u, v) := by
    rw [hW, Catalogue.couponWords, key, words]
  have ht : C.couponTable (Fin.cast hc k) = G := by
    rw [hT, Catalogue.couponTable, key, table]
  refine ⟨?_, ?_, ?_⟩
  · rw [catIdx, C.tableCoupon_input, hw]
  · rw [catIdx, C.tableCoupon_output, hw]
  · exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf (Fin.cast hc k)).congr
      fun y x => by rw [RingHom.id_apply, ht]

end EvenDatumCore

end SymPlGH.Record.Direct
