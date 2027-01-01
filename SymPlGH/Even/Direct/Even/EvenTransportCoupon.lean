module

public import SymPlGH.Even.Direct.Even.EvenTransportSel
public import SymPlGH.Even.Direct.TransportSelCoupon
public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices

/-!
# The hypothesis `couponSel` at a transport coupon of the even datum

Lemma 14.34 (natural gates; the reader squares of Lemma 14.24 are applied at each travelling argument, bent for the
reverse orientation), Lemma 14.32 (the current is read by the points of `Q_s`, carried through the
transport), Lemmas 14.24 and 14.34, with Lemma 14.24 (for `Q_s` and a fundamental carry the vacuum
point passes literally, by Corollary
13.8).

A coupon of the table with words `x M → N x` (`couponWords k = ([x, M], [N, x])` in datum letters)
whose matrix is natural for the passages of every code (`CodeNatural`, Lemma 14.34) and has the two code
squares of Lemma 14.34 (`LetterCode`, `CurrentCode`) keeps the selected parts from an input selected word
to `swapSel` (`couponSel_transport_of_code`); the letters of the output word are those of the coupon
(`couponLetters_transport`). The squares are lifted to the opened readers of the datum
(`letterSquare_datum`, `currentSquare_datum`) and the conclusion is `couponSel_swap`.

The code squares follow from the naturality of the matrix at the output point
(`letterCode_transport`, `currentCode_transport`) when

* the travelling letter is read by the point reader of its code at a point `p` which passes the current
  `M` literally, and
* the currents `M` and `N` are read by the point reader of one code at a point `p'` which passes the
  travelling letter literally.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

section Casts

variable {n : ℕ} {dim : Fin n → ℕ} {𝕜 : Type}

/-- Heterogeneously equal matrices along equal words map to heterogeneously equal matrices. -/
theorem heq_map_of_heq {𝕜' : Type} (φ : 𝕜 → 𝕜') :
    ∀ {u v u' v' : List (Fin n)}, u = u' → v = v' → ∀ (M : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
      (M' : Matrix (WordIdx dim v') (WordIdx dim u') 𝕜), HEq M M' → HEq (M.map φ) (M'.map φ) := by
  intro u v u' v' hu hv M M' h
  subst hu hv
  obtain rfl := eq_of_heq h
  rfl

/-- For heterogeneously equal matrices along equal words, every entry of the second matrix is an
    entry of the first. -/
theorem entries_of_heq :
    ∀ {u v u' v' : List (Fin n)}, u = u' → v = v' → ∀ (M : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
      (M' : Matrix (WordIdx dim v') (WordIdx dim u') 𝕜), HEq M M' → ∀ o i, ∃ o' i', M' o i = M o' i' := by
  intro u v u' v' hu hv M M' h o i
  subst hu hv
  obtain rfl := eq_of_heq h
  exact ⟨o, i, rfl⟩

end Casts

/-- Passing the reference transfers along heterogeneous equality. -/
theorem passesReference_of_heq {L : ExactFieldPresentation} {R : RecordDatum L} :
    ∀ {u v u' v' : List (Fin R.letters)}, u = u' → v = v' →
      ∀ (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
      (M' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K), HEq M M' →
      PassesReference u v M → PassesReference u' v' M' := by
  intro u v u' v' hu hv M M' h hM
  subst hu hv
  obtain rfl := eq_of_heq h
  exact hM

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e names dimOf} {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

variable (C) in
/-- The complex matrix of a coupon of the table on datum words equal to `a b` and `d a`. -/
def transportMatrix (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]) :
    Matrix (WordIdx C.dim [d, a]) (WordIdx C.dim [a, b]) ℂ :=
  cast (by rw [hin, hout]) (C.couponMatrixC k)

/-- The coupon matrix of a transport key is heterogeneously equal to the transport matrix. -/
theorem transportMatrix_heq (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]) :
    HEq (C.couponMatrixC k) (C.transportMatrix k hin hout) := (cast_heq _ _).symm

end EvenDatumCore

end SymPlGH.Record.Direct
