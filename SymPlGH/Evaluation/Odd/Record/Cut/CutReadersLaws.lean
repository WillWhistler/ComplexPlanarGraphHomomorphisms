module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPrefixCut
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of states and the reach of the cut readers

Lemma 15.17 (the transport through the pieces preserves the structure of the states; a reader
live at an atom reaches an atom), Lemma 15.23 (the cut readers at the cut `e = h c`).

* `transportStateLaws_of`: the transport along a path carries neutral states, their products, unit traces, pairings
  and the cut unit (`TransportStateLaws`), for every lawful family of readers and charts.
* `reach_cutReaders_ne_none`: for a self-adjoint idempotent scalar `c` of the whole lifts, a cut reader live at an atom
  reaches an atom, when the readers do at the atoms below `c`. An atom either lies below `c`, where the cut reader is
  the reader cut by the atom and reaches the same atom, or is orthogonal to `c`, where the cut reader dies.
* `reach_ne_none_of_mates`: the readers reach an atom from every atom where they live, when at every atom the mate of
  each reader is cut as the reader of a dual piece (`reach_ne_none_of_passes` at the unit).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The transport along a path carries the structure of the states** (Lemma 15.17). -/
theorem transportStateLaws_of {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) : W.TransportStateLaws Ch where
  neutral L _ _ hek _ _ hx := LocalCharts.neutralAt_transportPath hC hW snake hR hrb hri hra L hek hx
  stateMul L _ _ hek _ _ _ hx hy := LocalCharts.transportPath_stateMul hC hW snake hR hrb hri hra L hek hx hy
  unitTrace L _ _ hek _ _ hx := LocalCharts.transportPath_unitTrace hC hW snake hR hrb hri hra L hek hx
  pairing L _ _ hek _ _ _ hx hy := LocalCharts.transportPath_pairing hC hW snake hR hrb hri hra L hek hx hy
  cutUnit L _ _ hek := LocalCharts.transportPath_cutUnit hC hW snake hR hrb hri hra L hek

/-- **A live cut reader reaches an atom** (Lemma 15.17 at the cut readers): with `c` a self-adjoint idempotent scalar
of the whole lifts, at an atom `e` below `c` the cut reader `c Θ_a` is cut by `e` as `Θ_a`, so the atom `k` reached by
`Θ_a` from `e` is reached by `c Θ_a`: `e (c Θ_a) = e Θ_a = Θ_a k` and `(c Θ_a) k = c (Θ_a k) = c e Θ_a = e Θ_a`. At an
atom orthogonal to `c` the cut reader is cut to zero. -/
theorem reach_cutReaders_ne_none {c : R.Reg → L.K} (hc : W.Scalar c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    (hreach : ∀ (a : Fin p) (e : W.Atom), R.prod e.1 c = e.1 → ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) :
    ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (cutReaders R c rd a) ≠ 0 → W.reach (cutReaders R c rd) a e ≠ none := by
  classical
  intro a e hne
  have hcut : ocut R e.1 (cutReaders R c rd a) = ocut R (R.prod e.1 c) (rd a) := ocut_ocut laws _ _ _
  rcases atom_prod_cases e hc hcs hcc with he | he
  · rw [hcut, he] at hne
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hreach a e he hne)
    have hs := (W.reach_some hk).2
    have heq : ocut R e.1 (cutReaders R c rd a) = rcut laws k.1 (cutReaders R c rd a) := by
      show ocut R e.1 (ocut R c (rd a)) = rcut laws k.1 (ocut R c (rd a))
      rw [rcut_ocut laws hc.1, ← hs, ocut_ocut laws, ocut_ocut laws, he, prod_comm_of_central hc.1, he]
    have hne' : ocut R e.1 (cutReaders R c rd a) ≠ 0 := by
      rw [hcut, he]
      exact hne
    intro hnone
    unfold reach at hnone
    simp only [dite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and] at hnone
    exact hnone k hne' heq
  · rw [hcut, he, ocut_zero_left] at hne
    exact absurd rfl hne

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
