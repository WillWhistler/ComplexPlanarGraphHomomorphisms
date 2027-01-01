module

public import SymPlGH.Even.Direct.CapDiagDatum
public import SymPlGH.Even.Direct.TransportSelCoupon
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps

/-!
# A cap coupon of the even datum vanishes off the diagonal at its unit value

See Section 14: a genuine cup intertwines `Theta_i` with its mate.

The cap coupon of a letter is natural, so at its consistent label its value at the unit is the genuine cap beside the
regular coordinates (`unitOf_datumCap`). Over the even record datum of the route the genuine cap kills the transported
readers of `bᵛ b` at two different positions (`capDiag_ne`), so the cap coupon at its unit value vanishes on the
selection of its input word at positions that differ (`unitOf_datumCap_selAt_eq_zero`), in particular at the positions
of a selected word whose two slots differ (`unitOf_datumCap_posOf_eq_zero`).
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

/-- **The value at the unit of a cap coupon** at its consistent label (Section 14; Section 13): the genuine cap
beside the regular coordinates. -/
theorem unitOf_datumCap (laws : R.Laws) (b : Fin R.letters) (g : R.Perms)
    (hc : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap R b)) g) :
    HEq (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap R b)) g)
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R b) := by
  rw [unitOf_coupon_natural laws _ (naturalCoupon_datumCap laws b) g hc]
  have key : ∀ {u v : List (Fin R.letters)}, u = [R.dual b, b] → v = [] →
      ∀ M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K, HEq M (letterCapMat R b) →
      HEq (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R b) := by
    intro u v hu hv M hM
    subst hu hv
    obtain rfl := eq_of_heq hM
    rw [conjugate_eq_of_passes laws
      (show PassesReference [R.dual b, b] [] (letterCapMat R b) from fun p q => laws.cap_natural b p q)]
  exact key (datumCap_input R b) (datumCap_output R b) _ (RecordDatum.heq_signatureMat_datumCap b)

end Unit

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **A cap coupon at its unit value vanishes off the diagonal** (Section 14): on the selection of its input
word `bᵛ b` at two positions that differ, the slots of the dual letter and of the letter being paired by the genuine
cap. -/
theorem unitOf_datumCap_selAt_eq_zero (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length))
    (g : (C.datum f conj).Perms)
    (hcn : (C.datum f conj).ConsistentNode laws
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap (C.datum f conj) b)) g)
    (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    (C.datum f conj).unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap (C.datum f conj) b)) g *
      (C.datum f conj).selAt laws ((C.datum f conj).signature.input (datumCap (C.datum f conj) b)) p = 0 := by
  have key : ∀ {u v : List (Fin (C.datum f conj).letters)}, u = [(C.datum f conj).dual b, b] → v = [] →
      ∀ U : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim v)
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim u) L.K,
      HEq U ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) b) →
      U * (C.datum f conj).selAt laws u p = 0 := by
    intro u v hu hv U hU
    subst hu hv
    obtain rfl := eq_of_heq hU
    have hsel : (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] p =
        (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] (fun k => if k = 0 then p 0 else p 1) :=
      (selAt_pair laws _ _ p).trans (selAt_pair laws _ _ _).symm
    rw [hsel]
    exact C.capDiag_ne hf hc laws b (p 0) (p 1) hp
  exact key (datumCap_input (C.datum f conj) b) (datumCap_output (C.datum f conj) b) _
    (unitOf_datumCap laws b g hcn)

end EvenDatumCore

end SymPlGH.Record.Direct
