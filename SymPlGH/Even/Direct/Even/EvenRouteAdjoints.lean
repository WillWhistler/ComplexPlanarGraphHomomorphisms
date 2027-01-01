module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Compile.CompileAdjoints

/-!
# The adjoint coupons of the even record datum of the route

See Lemma 14.23 with Lemma 13.25 (the adjoints of the children of owners are coupons of
the signature), Lemma 14.37 (at an adjoint the entry conjugates the child scalar), and Section 14
(the genuine cups and caps). In the signature of the datum the adjoint of the genuine cup of a letter
`b` is the genuine cap of its dual and conversely (`mapRep_cupCoupon`, `mapRep_capCoupon` with
`conj 1 = 1`); the adjoints among the coupons of the table are given by a map of the table whose
words are exchanged and whose entries are conjugated and transposed (`CouponAdjoints`). Together they
are the node adjoints of the datum (`EvenDatumCore.nodeAdjoints`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {L : ExactFieldPresentation}

/-- **The adjoints among the coupons of the table** (Lemmas 13.25 and 14.23): `adj k = some k'` when
the words of `k'` are those of `k` exchanged and its entries, read in `ℂ`, are the complex conjugates of
those of `k`, output and input exchanged. -/
structure CouponAdjoints (C : EvenDatumCore K' e names dimOf) where
  adj : Fin C.coupons → Option (Fin C.coupons)
  words : ∀ k k', adj k = some k' → C.couponWords k' = ((C.couponWords k).2, (C.couponWords k).1)
  entries : ∀ k k', adj k = some k' → ∀ o i, e (C.couponTable k' o i) = starRingEnd ℂ (e (C.couponTable k i o))

namespace EvenDatumCore

variable (C : EvenDatumCore K' e names dimOf) {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- Dualizing a letter twice gives it back. -/
theorem dualAt_dualAt (j : Fin (2 * names.length)) : dualAt (dualAt j) = j := by
  have h := nameLetter_nameOf j
  simp only [dualAt, nameOf_nameLetter, orientOf_nameLetter, Bool.not_not]
  exact h

/-- The signature coupon of a coupon of the table. -/
def tableCoupon (f : ℂ → L.K) (conj : L.K →+* L.K) (k : Fin C.coupons) : Fin (C.datum f conj).signature.coupons :=
  ⟨k.val, by simp only [RecordDatum.signature]; have := k.2; change k.val < C.coupons + _ + _; omega⟩

/-- The inputs of a table coupon are its input letters. -/
theorem tableCoupon_input (k : Fin C.coupons) :
    (C.datum f conj).signature.input (C.tableCoupon f conj k) = (C.couponWords k).1.map C.lo := by
  have h : (k : ℕ) < (C.datum f conj).coupons := k.2
  simp only [RecordDatum.signature, tableCoupon, h, ↓reduceDIte]
  rfl

/-- The outputs of a table coupon are its output letters. -/
theorem tableCoupon_output (k : Fin C.coupons) :
    (C.datum f conj).signature.output (C.tableCoupon f conj k) = (C.couponWords k).2.map C.lo := by
  have h : (k : ℕ) < (C.datum f conj).coupons := k.2
  simp only [RecordDatum.signature, tableCoupon, h, ↓reduceDIte]
  rfl

/-- **A coupon of the table denotes its entries** (Lemma 14.34). -/
theorem mapRep_tableCoupon (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)) (fun o i => φ (C.couponTable k o i)) := by
  have h1 : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  intro y x
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, RecordDatum.signatureMat, h1, ↓reduceDIte]
  refine mapRep_cast (C.datum f conj) (C.tableCoupon_input k) rfl _ _ (fun o i => φ (C.couponTable k o i)) ?_ y x
  intro y x
  refine mapRep_cast (C.datum f conj) rfl (C.tableCoupon_output k) _ _ (fun o i => φ (C.couponTable k o i)) ?_ y x
  intro y x
  exact C.coupon_entry hf φ hφ k y x

/-- The adjoint of a coupon of the signature: of a coupon of the table by `A`, of the genuine cup of a
letter the genuine cap of its dual, of the genuine cap of a letter the genuine cup of its dual. -/
def adjointOf (f : ℂ → L.K) (conj : L.K →+* L.K) (A : CouponAdjoints C)
    (k : Fin (C.datum f conj).signature.coupons) : Option (Fin (C.datum f conj).signature.coupons) :=
  if h : k.val < C.coupons then (A.adj ⟨k.val, h⟩).map (C.tableCoupon f conj)
  else if h' : k.val < C.coupons + 2 * names.length then
    some (datumCap (C.datum f conj) ((C.datum f conj).dual ⟨k.val - C.coupons, by change _ < 2 * names.length; omega⟩))
  else some (datumCup (C.datum f conj) ((C.datum f conj).dual ⟨k.val - C.coupons - 2 * names.length, by
    change _ < 2 * names.length
    have := k.2; simp only [RecordDatum.signature] at this; change k.val < C.coupons + 2 * names.length + 2 * names.length at this; omega⟩))

end EvenDatumCore

end SymPlGH.Record.Direct
