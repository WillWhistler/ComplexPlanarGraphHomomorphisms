module

public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.TransportSelCoupon
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat

/-!
# A read cup of the even datum reads one slot at its two legs

Lemma 14.34 (a genuine cup intertwines `Θ_i` with its mate, Lemma 13.23) and the
leaf rule of Lemma 14.34 (a genuine cup has `(Θ_i ⊗ 1) cup = (1 ⊗ Θ_iᵛ) cup`, hence selection at
`i, j` vanishes for `i ≠ j`; the cup is followed by its output reader layer).

The cup coupon of a letter is natural, so at its consistent label its value at the unit is the genuine cup beside the
regular coordinates (`unitOf_datumCup`); so is the cup coupon of a datum letter retyped along its words
(`unitOf_castCup`). Over the even record datum of the route the transported readers of `b bᵛ` at two different
positions kill the genuine cup (`cupDiag_ne`), so readers at two different positions after the genuine cup vanish
(`selAt_mul_cup_eq_zero`). Hence a read cup of a datum letter, its cup coupon retyped along its words followed by the
readers of its two legs, has a nonzero value at a consistent labelling only if its two readers carry the same value
(`readCup_diag`); the read cup of a letter of the route is one (`cupLR_readVals_diag`), and so is the typed image of
one over a datum of the typed names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Unit

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The value at the unit of a cup coupon** at its consistent label (Lemma 14.24); Lemma 13.19: the genuine cup
beside the regular coordinates. -/
theorem unitOf_datumCup (laws : R.Laws) (b : Fin R.letters) (g : R.Perms)
    (hc : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)) g) :
    HEq (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)) g)
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R b) := by
  rw [unitOf_coupon_natural laws _ (naturalCoupon_datumCup laws b) g hc]
  have key : ∀ {u v : List (Fin R.letters)}, u = [] → v = [b, R.dual b] →
      ∀ M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K, HEq M (letterCupMat R b) →
      HEq (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R b) := by
    intro u v hu hv M hM
    subst hu hv
    obtain rfl := eq_of_heq hM
    rw [conjugate_eq_of_passes laws
      (show PassesReference [] [b, R.dual b] (letterCupMat R b) from fun p q => laws.cup_natural b p q)]
  exact key (datumCup_input R b) (datumCup_output R b) _ (RecordDatum.heq_signatureMat_datumCup b)

/-- The value and the consistency of a coupon retyped along its words. -/
theorem unitOf_couponCast (laws : R.Laws) (k : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (h₁ : R.signature.output k = v) (h₂ : R.signature.input k = u)
    (g : Expr.Labels R.Perms R.readerCount
      (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))) :
    ∃ g₀ : R.Perms,
      HEq (R.unitOf laws (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) g)
        (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k) g₀) ∧
      (R.ConsistentNode laws (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) g →
        R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k) g₀) := by
  subst h₁ h₂
  exact ⟨g, HEq.rfl, id⟩

/-- **The value at the unit of the genuine cup of a datum letter retyped along its words** at a consistent labelling:
the genuine cup of the letter beside the regular coordinates. -/
theorem unitOf_castCup (laws : R.Laws) (b : Fin R.letters) {u v : List (Fin R.letters)}
    (hout : R.signature.output (datumCup R b) = v) (hin : R.signature.input (datumCup R b) = u)
    (g : Expr.Labels R.Perms R.readerCount
      (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)))))
    (hc : R.ConsistentNode laws
      (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)))) g) :
    HEq (R.unitOf laws (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)))) g)
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R b) := by
  obtain ⟨g₀, hU, hc₀⟩ := unitOf_couponCast laws (datumCup R b) hout hin g
  exact hU.trans (unitOf_datumCup laws b g₀ (hc₀ hc))

end Unit

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **Readers at two different positions after a genuine cup vanish** (Lemmas 13.23 and 14.34): on a word equal to
`b bᵛ`, the transported readers at positions that differ kill the genuine cup of `b` beside the regular coordinates. -/
theorem selAt_mul_cup_eq_zero (laws : (C.datum f conj).Laws) (b : Fin (C.datum f conj).letters) (p : ℕ → ℕ)
    (hp : p 0 ≠ p 1) :
    ∀ {v : List (Fin (C.datum f conj).letters)}, v = [b, (C.datum f conj).dual b] →
      ∀ U : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim v)
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
      HEq U ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) b) →
      (C.datum f conj).selAt laws v p * U = 0 := by
  intro v hv U hU
  subst hv
  obtain rfl := eq_of_heq hU
  have hsel : (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] p =
      (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then p 0 else p 1) :=
    (selAt_pair laws _ _ p).trans (selAt_pair laws _ _ _).symm
  refine (congrArg (fun M => M * ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ
    letterCupMat (C.datum f conj) b)) hsel).trans ?_
  exact C.cupDiag_ne hf hc laws b (p 0) (p 1) hp

include hf hc in
/-- **A read cup of a datum letter that does not vanish reads one slot at its two legs**
(Lemmas 13.23 and 14.34): the cup
coupon of a datum letter retyped along its words, followed by the readers of its two legs, has at a consistent
labelling whose value at the unit does not vanish the same value at its two readers. -/
theorem readCup_diag (laws : (C.datum f conj).Laws) (b x x' : Fin (C.datum f conj).letters)
    (hin : (C.datum f conj).signature.input (datumCup (C.datum f conj) b) = [])
    (hout : (C.datum f conj).signature.output (datumCup (C.datum f conj) b) = [x, x'])
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout (castSource hin
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])))
    (hcn : (C.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout
      (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])) ℓ)
    (hne : (C.datum f conj).unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout
      (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])) ℓ *
      (C.datum f conj).selAt laws [] ((C.datum f conj).posOf []) ≠ 0) :
    (readVals (readsOn (S := (C.datum f conj).signature) [x, x']) ℓ.2.2).getD 0 0 =
      (readVals (readsOn (S := (C.datum f conj).signature) [x, x']) ℓ.2.2).getD 1 0 := by
  by_contra hij
  apply hne
  have hR := unitOf_readsOn laws [x, x'] ℓ.2.2 hcn.2.1
  have hp : readsPos [x, x'] ℓ.2.2 0 ≠ readsPos [x, x'] ℓ.2.2 1 := hij
  have hz := C.selAt_mul_cup_eq_zero hf hc laws b _ hp (hout.symm.trans (datumCup_output _ b)) _
    (unitOf_castCup laws b hout hin ℓ.2.1 hcn.1)
  rw [(C.datum f conj).unitOf_comp laws _ _ ℓ hcn, hR, hz, Matrix.zero_mul]

end EvenDatumCore

section Route

end Route

end SymPlGH.Record.Direct
