module

public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Even.Direct.Even.EvenTransportSel
public import SymPlGH.Even.Direct.TransportSelCoupon
public import SymPlGH.Evaluation.Odd.Record.RowsSummed
public import SymPlGH.Even.Direct.Even.EvenTransportCoupon

/-!
# The passages of the rails keep the selection of the letter, the rails summed

Lemma 14.24 (the incoming slot and its slot transported at the exit act by the same projection on the gate),
Lemmas 14.36 and 14.37 (the rails are summed and never selected), Lemma 13.23 (the code readers), with Lemma 13.19.

A swap `[a, b] → [c, a]` with the reader square of its letter (`LetterSquare`) keeps the selection of the letter when
the strand `c` on its output is summed (`selMapS_of_letterSquare`): the reader of the letter at a slot passes the swap,
and two readers of the letter at different slots are orthogonal. For a natural coupon whose matrix passes the
reference this is the clause of `CouponSelS` at the coupon (`selMapS_coupon_swap`).

At the typed datum of the route, the matrix of the passage of a rail through `z` at the right lift `ρ` on its typed
words (`railSwapMatrix`) is the matrix of the typed coupon (`heq_signatureMat_railSwap`) and passes the reference
(`passesReference_railSwap`). When it carries the code reader of the letter to the code reader passed through the
rail (`LetterCode`), it has the reader square of the letter (`letterSquare_railSwap`), and the typed coupon keeps the
selection of the letter with every typed copy of the rail summed (`routeRail_selMapS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

/-! ## The selection of the letter through a swap, the strand summed -/

section Swap

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A swap with the reader square of its letter keeps the selection of the letter, the strand
summed** (Lemmas 14.24, 14.36 and 14.37): the image of the selection at `p` vanishes under every
selection of the output differing from
`q` at the letter, when the output keeps the position of the letter (`q 1 = p 0`). -/
theorem selMapS_of_letterSquare (laws : R.Laws) (sm : Fin R.letters → Bool) {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [c, a]) (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (hA : LetterSquare laws U) (hc : sm c = true) (p q : ℕ → ℕ) (hq : q 1 = p 0) : SelMapS laws sm U p q := by
  intro r hr
  have h1 : r 1 ≠ p 0 := by
    intro h
    apply hr
    intro k hk hsm
    match k, hk with
    | 0, _ =>
        change sm c = false at hsm
        rw [hc] at hsm
        exact Bool.noConfusion hsm
    | 1, _ => rw [hq, h]
  have hin : R.selAt laws [a, b] p = firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim [b]) *
      passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit) := by
    change firstOn _ _ * passOn _ (R.selAt laws [b] fun k => p (k + 1)) = _
    rw [selAt_single]
  have hout : R.selAt laws [c, a] r = firstOn (R.readerAt c (r 0)) (WordIdx R.letterDim [a]) *
      passOn (R.refPassage laws c) (firstOn (R.readerAt a (r 1)) Unit) := by
    change firstOn _ _ * passOn _ (R.selAt laws [a] fun k => r (k + 1)) = _
    rw [selAt_single]
  rw [hin, hout, ← Matrix.mul_assoc U, hA (p 0)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passOn (R.refPassage laws c) (firstOn (R.readerAt a (r 1)) Unit)), passOn_mul,
    firstOn_mul, R.readerAt_mul laws a (r 1) (p 0), ite_eq_right h1, firstOn_zero, passOn_zero, Matrix.zero_mul,
    Matrix.mul_zero]

/-- **A swap passing the reference with the reader square of its letter keeps its selection, the strand summed**,
on words equal to `a b` and `c a`. -/
theorem selMapS_conjugate_swap (laws : R.Laws) (sm : Fin R.letters → Bool) {a b c : Fin R.letters} :
    ∀ {u v : List (Fin R.letters)}, u = [a, b] → v = [c, a] →
      ∀ (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
      (B : Matrix (WordIdx R.letterDim [c, a]) (WordIdx R.letterDim [a, b]) L.K), HEq M B →
      PassesReference [a, b] [c, a] B → LetterSquare laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) → sm c = true →
      ∀ p q : ℕ → ℕ, q 1 = p 0 →
        SelMapS laws sm (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M) p q := by
  intro u v hu hv M B hMB hpass hA hc p q hq
  subst hu hv
  obtain rfl := eq_of_heq hMB
  rw [conjugate_eq_of_passes laws hpass]
  exact selMapS_of_letterSquare laws sm _ hA hc p q hq

/-- **A swap coupon keeps the selection of its letter, the strand summed** (Lemmas 14.24, 14.36 and 14.37): a coupon
of the signature with words `a b → c a`, whose matrix passes the reference and has the reader square of its letter, at
a consistent label; the clause of `CouponSelS` at the coupon. -/
theorem selMapS_coupon_swap (laws : R.Laws) (sm : Fin R.letters → Bool) (k : Fin R.signature.coupons)
    {a b c : Fin R.letters} (hin : R.signature.input k = [a, b]) (hout : R.signature.output k = [c, a])
    (B : Matrix (WordIdx R.letterDim [c, a]) (WordIdx R.letterDim [a, b]) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference [a, b] [c, a] B) (hA : LetterSquare laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B))
    (hc : sm c = true) (g : R.Perms)
    (hcons : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) (p q : ℕ → ℕ) (hq : q 1 = p 0) :
    SelMapS laws sm (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) p q := by
  have hnat : R.NaturalCoupon laws k :=
    naturalCoupon_of_passes laws k (passesReference_of_heq hin.symm hout.symm B (R.signatureMat k) hB.symm hpass)
  rw [unitOf_coupon_natural laws k hnat g hcons]
  exact selMapS_conjugate_swap laws sm hin hout (R.signatureMat k) B hB hpass hA hc p q hq

end Swap

/-! ## The rails of the route at the typed datum -/

section RouteRailSel

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws} {rotIdx : Letter → Fin C.coupons} {a : Letter}

variable (TD C s rotIdx a) in
/-- **The matrix of the passage of a rail through a letter at a right lift, on its typed words**: the entries of the
coupon of the route at the index lists. -/
def railSwapMatrix (z : Letter) (ρ : Equiv.Perm V) :
    Matrix (WordIdx TD.dim [TD.lo (typedLetter s a (railLineLift s κ.names z ρ)),
        TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))])
      (WordIdx TD.dim [TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)),
        TD.lo (typedLetter s a ρ)]) L.K :=
  Matrix.of fun o i => C.couponTable (rotIdx z) (idxList TD.dim _ o) (idxList TD.dim _ i)

/-- **The words of the typed passage of a rail in the signature** of the typed datum. -/
theorem railSwap_input (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter) (ρ : Equiv.Perm V) :
    (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))) =
      [TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)), TD.lo (typedLetter s a ρ)] := by
  rw [TD.tableCoupon_input, typedRail_words hTC ha hrail rotIn rotOut z ρ]
  rfl

/-- The output letters of the rail swap coupon at `z` are the typed rail letter `a` followed by the
    typed canonical letter of `z`, both at the rail line lift of `z` and `ρ`. -/
theorem railSwap_output (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter) (ρ : Equiv.Perm V) :
    (TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))) =
      [TD.lo (typedLetter s a (railLineLift s κ.names z ρ)),
        TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))] := by
  rw [TD.tableCoupon_output, typedRail_words hTC ha hrail rotIn rotOut z ρ]
  rfl

/-- **The typed coupon of the passage of a rail has the matrix of the passage** on its typed words. -/
theorem heq_signatureMat_railSwap (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z])
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (z : Letter) (ρ : Equiv.Perm V) :
    HEq ((TD.datum f conj).signatureMat (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))))
      (railSwapMatrix TD C s rotIdx a z ρ) := by
  have hrep := TD.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hfT (hTC.num (.inl (rotIdx z, ρ)))
  rw [(hTC.num_spec _).2] at hrep
  exact heq_of_table (railSwap_input hTC ha hrail rotIn rotOut z ρ) (railSwap_output hTC ha hrail rotIn rotOut z ρ)
    _ (C.couponTable (rotIdx z)) (fun o i => hrep o i)

/-- **The matrix of the passage of a rail passes the reference of the typed datum** (Lemma 13.19), when it is natural
for every code. -/
theorem passesReference_railSwap (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z])
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (z : Letter) (ρ : Equiv.Perm V)
    (hnat : TD.CodeNatural (hTC.num (.inl (rotIdx z, ρ)))) :
    PassesReference (R := TD.datum f conj)
      [TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)), TD.lo (typedLetter s a ρ)]
      [TD.lo (typedLetter s a (railLineLift s κ.names z ρ)),
        TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))]
      (railSwapMatrix TD C s rotIdx a z ρ) := by
  have hp : PassesReference (R := TD.datum f conj)
      ((TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))))
      ((TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))))
      ((TD.datum f conj).signatureMat (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ))))) := by
    have h1 : (TD.tableCoupon f conj (hTC.num (.inl (rotIdx z, ρ)))).val < (TD.datum f conj).coupons :=
      (hTC.num (.inl (rotIdx z, ρ))).2
    simp only [RecordDatum.signatureMat, h1, ↓reduceDIte]
    refine passesReference_cast (TD.tableCoupon_input _) rfl _ _ ?_
    refine passesReference_cast rfl (TD.tableCoupon_output _) _ _ ?_
    exact TD.passesReference_tableCoupon hfT _ hnat
  exact passesReference_of_heq (railSwap_input hTC ha hrail rotIn rotOut z ρ)
    (railSwap_output hTC ha hrail rotIn rotOut z ρ) _ _ (heq_signatureMat_railSwap hTC ha hrail rotIn rotOut hfT z ρ) hp

/-- **The passage of a rail has the reader square of its letter at the typed datum** (Lemma 14.24), from the code form:
its complex matrix carries the code reader of the letter to the code reader passed through the rail. -/
theorem letterSquare_railSwap (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (z : Letter) (ρ : Equiv.Perm V)
    (hcode : TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
      (TD.lo (typedLetter s a ρ)) (TD.lo (typedLetter s a (railLineLift s κ.names z ρ)))
      ((railSwapMatrix TD C s rotIdx a z ρ).map L.complexEmbedding)) :
    LetterSquare laws ((1 : Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K) ⊗ₖ
      railSwapMatrix TD C s rotIdx a z ρ) :=
  TD.letterSquare_datum hfT hc laws _ _ _ _ hcode

end RouteRailSel

end SymPlGH.Record.Direct
