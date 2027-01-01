module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyControl
public import SymPlGH.Evaluation.Odd.Record.PassageCap
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyDuality
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

/-!
# The transport of the members through the readers (Lemma 15.17)

Lemma 15.17 (exactly one `k` has `r := eΘk = eΘ ≠ 0`, and the mate satisfies `kΘ^∨e = Θ^∨e`; the transported
index is used at the far end of a passage), Lemma 15.16 (separate coordinates of the same point support can carry
different permutations).

A member is carried across a letter reader by reader: through a live reader `Θ_a` the member `e` goes to the member
`k` with `e Θ_a = Θ_a k` (`WholeLifts.reach`). Distinct members are orthogonal (`WholeLifts.atom_prod_eq_zero_of_ne`),
so the reached member is unique (`WholeLifts.reach_target_unique`) and the transport through one reader is injective
on the live members (`WholeLifts.reach_injective`). The mate of the reader carries `k` back to `e`,
`k Θ_a^∨ = Θ_a^∨ e` (`WholeLifts.mate_of_reach`); together, the transport through every live reader
(`WholeLifts.transport_of_reach`). On the identity of a letter the members are carried by one transport
when the readers of a decomposition of the identity carry them alike (`ocut_oid_of_readers`); different readers of
one letter may carry a member to different members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The right cut of a sum is the sum of the right cuts.** -/
theorem rcut_finsum_right {ι : Type} {u v : List (Fin R.letters)} (k : R.Reg → L.K) (s : Finset ι)
    (f : ι → R.OMap u v) : rcut laws k (∑ i ∈ s, f i) = ∑ i ∈ s, rcut laws k (f i) := by
  unfold rcut
  rw [otensor_sum_left, ocast_sum]

/-- **The right cut of the zero map is zero.** -/
theorem rcut_zero_right {u v : List (Fin R.letters)} (k : R.Reg → L.K) : rcut laws k (0 : R.OMap u v) = 0 := by
  have h := rcut_finsum_right (laws := laws) k (∅ : Finset Unit) (fun _ => (0 : R.OMap u v))
  simpa using h

namespace WholeLifts

variable {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
/-- **Distinct members are orthogonal.** -/
theorem atom_prod_eq_zero_of_ne {e k : W.Atom} (h : e ≠ k) : R.prod e.1 k.1 = 0 := by
  rcases atom_prod_cases e k.2.1 k.2.2.1 k.2.2.2.1 with h1 | h1
  · rcases atom_prod_cases k e.2.1 e.2.2.1 e.2.2.2.1 with h2 | h2
    · exfalso
      apply h
      apply Subtype.ext
      rw [← h1, prod_comm_of_central e.2.1.1, h2]
    · exfalso
      apply e.2.2.2.2.1
      rw [← h1, prod_comm_of_central e.2.1.1, h2]
  · exact h1

/-- **A nonzero right cut of a map by a member determines the member.** -/
theorem eq_of_rcut_eq {u v : List (Fin R.letters)} {f : R.OMap u v} {k k' : W.Atom}
    (hne : rcut laws k.1 f ≠ 0) (h : rcut laws k.1 f = rcut laws k'.1 f) : k = k' := by
  by_contra hkk
  apply hne
  calc rcut laws k.1 f = rcut laws k.1 (rcut laws k.1 f) := by
        rw [rcut_rcut k.2.1.1 k.2.1.1, k.2.2.2.1]
    _ = rcut laws k.1 (rcut laws k'.1 f) := by rw [← h]
    _ = rcut laws (R.prod k'.1 k.1) f := rcut_rcut k'.2.1.1 k.2.1.1 f
    _ = 0 := by rw [atom_prod_eq_zero_of_ne (Ne.symm hkk), rcut_zero_left]

/-- **A nonzero left cut of a map by a member determines the member.** -/
theorem eq_of_ocut_eq {u v : List (Fin R.letters)} {f : R.OMap u v} {e e' : W.Atom}
    (hne : ocut R e.1 f ≠ 0) (h : ocut R e.1 f = ocut R e'.1 f) : e = e' := by
  by_contra hee
  apply hne
  calc ocut R e.1 f = ocut R e.1 (ocut R e.1 f) := by rw [ocut_ocut laws, e.2.2.2.1]
    _ = ocut R e.1 (ocut R e'.1 f) := by rw [← h]
    _ = ocut R (R.prod e.1 e'.1) f := ocut_ocut laws _ _ f
    _ = 0 := by rw [atom_prod_eq_zero_of_ne hee, ocut_zero_left]

/-- **The member reached through a reader is unique** (Lemma 15.17: exactly one `k` with `e Θ k = e Θ`). -/
theorem reach_target_unique {a : Fin p} {e k k' : W.Atom} (hk : W.reach rd a e = some k)
    (h : ocut R e.1 (rd a) = rcut laws k'.1 (rd a)) : k' = k := by
  obtain ⟨hne, hr⟩ := W.reach_some hk
  refine eq_of_rcut_eq (f := rd a) ?_ (h.symm.trans hr)
  rw [← h]
  exact hne


/-- **A member with a reached member through a live reader reaches a member.** -/
theorem reach_ne_none_of_eq {a : Fin p} {e k : W.Atom} (hne : ocut R e.1 (rd a) ≠ 0)
    (h : ocut R e.1 (rd a) = rcut laws k.1 (rd a)) : W.reach rd a e ≠ none := by
  classical
  unfold reach
  split_ifs with hx
  · exact Option.some_ne_none _
  · exact absurd ⟨k, hne, h⟩ hx

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
