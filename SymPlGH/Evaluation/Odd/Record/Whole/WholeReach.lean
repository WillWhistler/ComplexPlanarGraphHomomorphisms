module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak
public import SymPlGH.Evaluation.Odd.Record.TransportPasses

/-!
# The atoms reached under a scalar projection and the incidence of the whole letters

Lemma 15.17 (the members at the atoms below the root; the atom reached through a piece,
`e Y_a = Y_a k`).

A self-adjoint idempotent scalar below an atom is zero or the atom (`atom_prod_cases`). If such a scalar `h` passes
the reader of a piece (`h Θ_a = Θ_a h`), the atom reached through the piece from an atom under `h` is under `h`
(`reach_le_of_passes`), and so is the atom reached along a path of such pieces (`trm_le_of_passes`). The incidence of
a whole type is balanced on every word (`ocut_inc_oid`), hence a scalar (`scalar_inc`), so every atom lies in it or is
orthogonal to it (`atom_inc_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **A self-adjoint idempotent scalar cut by an atom is zero or the atom** (minimality of the atom). -/
theorem atom_prod_cases (e : W.Atom) {z : R.Reg → L.K} (hz : W.Scalar z) (hs : R.star z = z)
    (hi : R.prod z z = z) : R.prod e.1 z = e.1 ∨ R.prod e.1 z = 0 := by
  have hcI : R.IsCentralIdem (R.prod e.1 z) := prod_central_idem laws ⟨e.2.1.1, e.2.2.2.1⟩ ⟨hz.1, hi⟩
  have hst : R.star (R.prod e.1 z) = R.prod e.1 z := by
    rw [star_prod laws, e.2.2.1, hs, prod_comm_of_central hz.1]
  have h1 : R.prod e.1 (R.prod e.1 z) = R.prod e.1 z := by
    rw [← R.prod_assoc laws, e.2.2.2.1]
  rcases e.2.2.2.2.2 _ (W.scalar_prod e.2.1 hz) hst hcI.2 h1 with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

/-- **The atom reached through a piece stays under a scalar projection that passes the reader** (Lemma 15.17): if
`h Θ_a = Θ_a h` and `e ≤ h`, the atom `k` with `e Θ_a = Θ_a k` is under `h`, since `Θ_a k = Θ_a (k h)` and the reader is
live at `e`. -/
theorem reach_le_of_passes {h : R.Reg → L.K} (hh : W.Scalar h) (hhs : R.star h = h) (hhi : R.prod h h = h)
    {a : Fin p} (hpass : ocut R h (rd a) = rcut laws h (rd a)) {e k : W.Atom} (hek : W.reach rd a e = some k)
    (he : R.prod e.1 h = e.1) : R.prod k.1 h = k.1 := by
  obtain ⟨hlive, hr⟩ := W.reach_some hek
  have key : rcut laws k.1 (rd a) = rcut laws (R.prod k.1 h) (rd a) := by
    calc rcut laws k.1 (rd a) = ocut R e.1 (rd a) := hr.symm
      _ = ocut R e.1 (ocut R h (rd a)) := by rw [ocut_ocut laws, he]
      _ = ocut R e.1 (rcut laws h (rd a)) := by rw [hpass]
      _ = rcut laws h (ocut R e.1 (rd a)) := (rcut_ocut laws e.2.1.1 h (rd a)).symm
      _ = rcut laws h (rcut laws k.1 (rd a)) := by rw [hr]
      _ = rcut laws (R.prod k.1 h) (rd a) := rcut_rcut k.2.1.1 hh.1 (rd a)
  rcases atom_prod_cases k hh hhs hhi with h' | h'
  · exact h'
  · exfalso
    apply hlive
    rw [hr, key, h']
    simpa using rcut_smul_left (0 : L.K) h (rd a)

/-- **The atom reached along a path stays under a scalar projection that passes the readers** (Section 15). -/
theorem trm_le_of_passes {h : R.Reg → L.K} (hh : W.Scalar h) (hhs : R.star h = h) (hhi : R.prod h h = h)
    (hpass : ∀ a, ocut R h (rd a) = rcut laws h (rd a)) {Lw : List (Fin p)} {e k : W.Atom}
    (hek : W.trm rd e Lw = some k) (he : R.prod e.1 h = e.1) : R.prod k.1 h = k.1 := by
  induction Lw generalizing e with
  | nil =>
    have hke : e = k := Option.some.inj hek
    subst hke
    exact he
  | cons a Lw ih =>
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    exact ih hrest (reach_le_of_passes hh hhs hhi (hpass a) hk' he)

/-- **The incidence of a whole type is balanced on every word of letters.** -/
theorem ocut_inc_oid (hW : W.Laws) (t : W.T) : ∀ w : List (Fin R.letters),
    ocut R (W.inc t) (oid laws w) = rcut laws (W.inc t) (oid laws w)
  | [] => (rcut_eq_ocut_of_nil (hW.inc_central t).1 (obimod_oid laws [])).symm
  | c :: w => by
    have hc := (hW.inc_central t).1
    show ocut R (W.inc t) (oid laws ([c] ++ w)) = rcut laws (W.inc t) (oid laws ([c] ++ w))
    rw [← otensor_oid_oid laws [c] w, ← otensor_ocut_left laws hc, hW.inc_letter t c,
      otensor_rcut_left laws hc _ _ (obimod_oid laws w).1, ocut_inc_oid hW t w, otensor_rcut_right]

/-- **The incidence of a whole type is a scalar.** -/
theorem scalar_inc (hW : W.Laws) (t : W.T) : W.Scalar (W.inc t) := by
  have hc := (hW.inc_central t).1
  refine ⟨hc, fun t' => ?_⟩
  have hP := hW.obimod_proj t'
  rw [← ocomp_oid_left laws (W.proj t') hP.1, ocut_ocomp, ocut_inc_oid hW t, ← rcut_ocomp hc _ _ hP]

/-- **An atom lies in the incidence of a whole type or is orthogonal to it.** -/
theorem atom_inc_cases (hW : W.Laws) (e : W.Atom) (t : W.T) :
    R.prod e.1 (W.inc t) = e.1 ∨ R.prod e.1 (W.inc t) = 0 :=
  atom_prod_cases e (scalar_inc hW t) (hW.inc_central t).2.1 (hW.inc_central t).2.2

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
