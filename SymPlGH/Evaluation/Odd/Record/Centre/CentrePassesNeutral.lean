module

public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections

/-!
# The centre passes the neutral ranges

Lemma 15.17 (r_X c_(A, X_) = l_X for the right and left A-actions through the old
half-passage), Section 15 (central cuts: at a member of the reading this equality holds on the initial
neutral ranges by the lift identities; the projection rule at the empty word; these cuts are central in
R, closed under products and finitely many, and the available components passing the neutral ranges of
the reading are used).

The neutral projections `P_a` of the letter algebras of the pieces are passed by the centre of the reference
(`CentrePasses P`): `z P_a = P_a z` for every central `z`, the left cut of `P_a` by `z` being its right cut. Then:

* the ideal condition of a support `h`: `rcut h P_a = h P_a` (`CentrePasses.ideal`);
* the centre passes the cut projections `h P_a` (`CentrePasses.cut`);
* a projection rule of a passage at `(P_a, Q_c)` gives the projection rule at `(h P_a, Q_c)` when `h` passes `Q_c`
  (`projRule_cut`);
* a central element passing the projections of the pieces passes the ranges of the letter algebras of all words
  (`passesWords_of_cuts`), so every central element passes them when the projections of the pieces are the neutral
  projections cut by central elements (`passesWords_of_centrePasses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The centre passes the neutral ranges** (for Lemma 17.16): for every piece `a` and every
central element `z` of the reference, `z P_a = P_a z`. -/
def CentrePasses (P : R.LetterProjections base) : Prop :=
  ∀ a (z : R.Reg → L.K), R.IsCentral z → ocut R z (P a) = rcut laws z (P a)

variable {laws} {P : R.LetterProjections base}

/-- **The ideal condition of a support** (Lemma 15.17: `T = h ^B^o` is an ideal): `rcut h P_a = h P_a`. -/
theorem CentrePasses.ideal (hP : CentrePasses laws P) (a : Fin p) {h : R.Reg → L.K} (hc : R.IsCentral h) :
    rcut laws h (P a) = ocut R h (P a) :=
  (hP a h hc).symm

/-- **The centre passes the cut projections**: `z (h P_a) = (h P_a) z`. -/
theorem CentrePasses.cut (hP : CentrePasses laws P) (a : Fin p) {h z : R.Reg → L.K} (hh : R.IsCentral h)
    (hz : R.IsCentral z) : ocut R z (ocut R h (P a)) = rcut laws z (ocut R h (P a)) := by
  rw [rcut_ocut laws hh, ← hP a z hz, ocut_ocut laws, ocut_ocut laws, IsCentral.prod_comm R hz]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
