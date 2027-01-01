module

public import SymPlGH.Even.Direct.Even.EvenTransportCoupon
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteTypedClosure

/-!
# A letter transport keeps the selected parts away from its new current

Lemma 14.24 (the reader squares hold at each travelling argument, bent for the reverse orientation, and the
incoming slot and its transported slot at exit act by the same projection on the gate; a transport
`β_(X,M) : XM → NX` has a separate position at each of `M, N`, and only the travelling word has a
continuation).

A map `U : a b → c a` with the reader square of its travelling letter `a` (`LetterSquare`) keeps the selected parts
away from its output port `0` when the output keeps the position of the letter (`selMapSkip_of_letterSquare`): the
reader of `a` at its position passes `U`, and the readers of `a` are idempotent. For a coupon of the table with words
`a b → d a`, natural for every code, whose complex matrix has the code form of the reader square of the travelling
letter (`LetterCode`), this is the clause of a letter transport at its bounded port, `CouponSwapSkipAt`
(`EvenDatumCore.couponSwapSkipAt_transport_of_code`). A coupon with zero entries has the clause at every port
(`EvenDatumCore.couponSwapSkipAt_of_zero`): its value at every consistent label is zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

section Skip

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map with the reader square of its travelling letter keeps the selected parts away from its output port `0`**
(Lemma 14.24), when the output keeps the position of the letter. -/
theorem selMapSkip_of_letterSquare (laws : R.Laws) {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [c, a]) (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (hA : LetterSquare laws U) (p q : ℕ → ℕ) (hq : q 1 = p 0) : SelMapSkip laws U p q 0 := by
  unfold SelMapSkip
  have hin : R.selAt laws [a, b] p = firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim [b]) *
      passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit) := by
    change firstOn _ _ * passOn _ (R.selAt laws [b] fun k => p (k + 1)) = _
    rw [selAt_single]
  have hskip : selAtSkip laws [c, a] q 0 =
      passOn (R.refPassage laws c) (firstOn (R.readerAt a (q 1)) Unit) := by
    change passOn _ (R.selAt laws [a] fun k => q (k + 1)) = _
    rw [selAt_single]
  rw [hskip, hin, hq]
  calc passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) *
        (U * (firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim [b]) *
          passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit)))
      = passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) *
          (passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) * U *
            passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit)) := by
        rw [← Matrix.mul_assoc U, hA (p 0)]
    _ = passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) *
          passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) * U *
            passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit) := by
        simp only [Matrix.mul_assoc]
    _ = passOn (R.refPassage laws c) (firstOn (R.readerAt a (p 0)) Unit) * U *
            passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit) := by
        rw [passOn_mul, firstOn_mul, R.readerAt_mul laws, ite_eq_left rfl]
    _ = U * (firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim [b]) *
          passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit)) := by
        rw [← hA (p 0), Matrix.mul_assoc]

/-- **A swap coupon whose matrix passes the reference and has the reader square of its letter**, on words equal to
`a b` and `c a`: it is natural and keeps the selected parts away from its output port `0` when the output keeps the
position of the letter. -/
theorem skip_conjugate_swap (laws : R.Laws) {a b c : Fin R.letters} :
    ∀ {u v : List (Fin R.letters)}, u = [a, b] → v = [c, a] →
      ∀ (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
      (B : Matrix (WordIdx R.letterDim [c, a]) (WordIdx R.letterDim [a, b]) L.K), HEq M B →
      PassesReference [a, b] [c, a] B → LetterSquare laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) →
      PassesReference u v M ∧ ∀ p q : ℕ → ℕ, q 1 = p 0 →
        SelMapSkip laws (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M)
          p q 0 := by
  intro u v hu hv M B hMB hpass hA
  subst hu hv
  obtain rfl := eq_of_heq hMB
  refine ⟨hpass, fun p q hq => ?_⟩
  rw [conjugate_eq_of_passes laws hpass]
  exact selMapSkip_of_letterSquare laws _ hA p q hq

end Skip

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e names dimOf} {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **A letter transport with the code form of the reader square of its travelling letter keeps the selected parts
away from its new current** (Lemmas 14.24 and 14.37): a coupon of the table with datum words `a b → d a`,
natural for every code, whose complex matrix carries the code reader of `a`, has the clause `CouponSwapSkipAt` at its
output port `0`. -/
theorem couponSwapSkipAt_transport_of_code (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (k : Fin C.coupons) (a b d : Fin (2 * names.length))
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a])
    (hcount : (C.datum f conj).readerCount d = (C.datum f conj).readerCount b) (nat : C.CodeNatural k)
    (hL : C.LetterCode a b d (C.transportMatrix k hin hout)) :
    CouponSwapSkipAt laws (C.tableCoupon f conj k) d 0 := by
  intro g su hsu hcn
  set BC := C.transportMatrix k hin hout with hBC
  have hBCh : HEq (C.couponMatrixC k) BC := C.transportMatrix_heq k hin hout
  set B : Matrix (WordIdx (C.datum f conj).letterDim [d, a]) (WordIdx (C.datum f conj).letterDim [a, b]) L.K :=
    BC.map f with hB
  have hk : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  have hmat : HEq ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) B :=
    ((C.datum f conj).signatureMat_heq_coupon _ hk).trans
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
  have hpass : PassesReference (R := C.datum f conj) [a, b] [d, a] B :=
    passesReference_of_heq (R := C.datum f conj) hin hout ((C.datum f conj).coupon k) B
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
      (C.passesReference_tableCoupon hf k nat)
  have hBmap : B.map L.complexEmbedding = BC := by
    ext o i
    obtain ⟨o', i', e'⟩ := entries_of_heq hin hout (C.couponMatrixC k) BC hBCh o i
    change L.complexEmbedding (f (BC o i)) = BC o i
    rw [e']
    exact hf _ (C.complexData.coupon_mem k o' i')
  obtain ⟨hp, ht⟩ := skip_conjugate_swap laws ((C.tableCoupon_input k).trans hin)
    ((C.tableCoupon_output k).trans hout) ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) B hmat hpass
    (letterSquare_datum hf hc laws a b d B (by rw [hBmap]; exact hL))
  have hnat : (C.datum f conj).NaturalCoupon laws (C.tableCoupon f conj k) := naturalCoupon_of_passes laws _ hp
  rw [unitOf_coupon_natural laws _ hnat g hcn]
  obtain ⟨-, e1⟩ := posOf_swapSel hcount su (hsu.trans ((C.tableCoupon_input k).trans hin))
  exact ht _ _ e1

/-- **A coupon with zero entries keeps the selected parts away from every port**: its value at every consistent label
is zero. -/
theorem couponSwapSkipAt_of_zero (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (laws : (C.datum f conj).Laws) (k : Fin C.coupons) (h0 : ∀ o i, C.couponTable k o i = 0)
    (d : Fin (2 * names.length)) (j : ℕ) : CouponSwapSkipAt laws (C.tableCoupon f conj k) d j := by
  intro g su hsu hcn
  have hnat := C.naturalCoupon_tableCoupon hf laws k (C.codeNatural_of_zero k h0)
  rw [unitOf_coupon_natural laws _ hnat g hcn]
  have hk : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  have hzero : (C.datum f conj).signatureMat (C.tableCoupon f conj k) = 0 := by
    ext o i
    obtain ⟨o', i', e'⟩ := entries_of_heq (C.tableCoupon_input k).symm (C.tableCoupon_output k).symm
      ((C.datum f conj).coupon k) _ ((C.datum f conj).signatureMat_heq_coupon _ hk).symm o i
    rw [e', Matrix.zero_apply]
    have hfz := hf _ (C.complexData.coupon_mem k o' i')
    have hz : C.complexData.coupon k o' i' = 0 := by
      change e (C.couponTable k _ _) = 0
      rw [h0, map_zero]
    change f (C.complexData.coupon k o' i') = 0
    rw [hz] at hfz ⊢
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp hfz
  unfold SelMapSkip
  rw [hzero]
  simp [conjugate]

end EvenDatumCore

end SymPlGH.Record.Direct
