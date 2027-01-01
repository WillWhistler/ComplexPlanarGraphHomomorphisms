module

public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach

/-!
# A live reader below a cut reaches an atom when its cut does

See Section 15.

Let `c` be a self-adjoint idempotent scalar of the whole lifts passing the readers. At an atom `e` below `c` the cut
reader `c Θ_a` is cut by `e` as `Θ_a`; when `c Θ_a` reaches `k` from `e`, `e Θ_a = (c Θ_a) k = Θ_a (c k)`, and `c k` is
`k` or zero, so `Θ_a` reaches `k` (`WholeLifts.reach_ne_none_of_cutReaders`). This is the converse of
`reach_cutReaders_ne_none`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **A reader live at an atom below `c` reaches an atom when the reader cut by `c` does** (Lemma 15.17). -/
theorem reach_ne_none_of_cutReaders {c : R.Reg → L.K} (hc : W.Scalar c) (hcs : R.star c = c)
    (hcc : R.prod c c = c) (hpass : ∀ a, ocut R c (rd a) = rcut laws c (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (cutReaders R c rd a) ≠ 0 →
      W.reach (cutReaders R c rd) a e ≠ none) :
    ∀ (a : Fin p) (e : W.Atom), R.prod e.1 c = e.1 → ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none := by
  classical
  intro a e he hne
  have hcut : ocut R e.1 (cutReaders R c rd a) = ocut R e.1 (rd a) := by
    show ocut R e.1 (ocut R c (rd a)) = ocut R e.1 (rd a)
    rw [ocut_ocut laws, he]
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hreach a e (by rw [hcut]; exact hne))
  have hs := (W.reach_some hk).2
  have hk' : ocut R e.1 (rd a) = rcut laws (R.prod c k.1) (rd a) := by
    rw [← hcut, hs, ← rcut_rcut hc.1 k.2.1.1]
    show rcut laws k.1 (ocut R c (rd a)) = rcut laws k.1 (rcut laws c (rd a))
    rw [hpass a]
  rcases atom_prod_cases k hc hcs hcc with hkc | hkc
  · rw [prod_comm_of_central hc.1, hkc] at hk'
    intro hnone
    unfold reach at hnone
    simp only [dite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and] at hnone
    exact hnone k hne hk'
  · rw [prod_comm_of_central hc.1, hkc, rcut_zero_left] at hk'
    exact absurd hk' hne

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
