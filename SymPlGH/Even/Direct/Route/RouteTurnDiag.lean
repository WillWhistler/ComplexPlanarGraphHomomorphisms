module

public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.CapDiagDatum
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag

/-!
# The read cups and caps of the letters of the even datum vanish off the diagonal

Lemmas 13.19 and 14.23: a genuine cup intertwines the selection with its mate.

Over the even record datum of the route, the read cup of a letter at two different positions vanishes
(`EvenDatumCore.readCupT_letter_route`), and so does the read cap (`EvenDatumCore.readCapT_letter_route`): the
letter hypotheses of `readCupT_eq_zero` and `readCapT_eq_zero`, from the diagonal laws of the genuine cups and caps of
the datum (`cupDiag_ne`, `capDiag_ne`). Through them the read cups (the genuine cups and the strip entries in their
read form) satisfy the TurnDiag law at their slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The read cup of a letter of the datum vanishes off the diagonal** (Lemmas 13.19 and 14.23): the letter hypothesis
of `readCupT_eq_zero`, from `cupDiag_ne`. -/
theorem readCupT_letter_route (laws : (C.datum f conj).Laws) (a : Letter) (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    readCupT (R := C.datum f conj) laws C.lo
      (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
      (forced_letterCupOf (R := C.datum f conj) laws C.lo (C.lo_dual_datum (f := f) (conj := conj))) [a] p = 0 := by
  have h := readCupT_letter_eq_zero (R := C.datum f conj) (laws := laws) C.lo (C.lo_dual_datum (f := f) (conj := conj))
    (C.cupsGenuine hf) (fun b i j hij => C.cupDiag_ne hf hc laws b i j hij) a p hp
  exact h

include hf hc in
/-- **The read cap of a letter of the datum vanishes off the diagonal** (Lemmas 13.19 and 14.23): the letter hypothesis
of `readCapT_eq_zero`, from `capDiag_ne`. -/
theorem readCapT_letter_route (laws : (C.datum f conj).Laws) (a : Letter) (p : ℕ → ℕ) (hp : p 0 ≠ p 1) :
    readCapT (R := C.datum f conj) laws C.lo
      (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
      (forced_letterCapOf (R := C.datum f conj) (laws := laws) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
      [a] p = 0 :=
  readCapT_letter_eq_zero C.lo (C.lo_dual_datum (f := f) (conj := conj)) (C.capsGenuine hf)
    (fun b i j hij => C.capDiag_ne hf hc laws b i j hij) a p hp

end EvenDatumCore

end SymPlGH.Record.Direct
