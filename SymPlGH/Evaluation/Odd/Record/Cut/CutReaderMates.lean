module

public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings

/-!
# The mates of cut readers whose mates are readers

Theorem 15.20 (the genuine dual reader on a dual pair), Lemma 15.17 (the mate on the dual pair is the bend
through the cup of the pair; the transport through a piece applied to the dual at `k`).

When the mate of the reader of every piece is the reader of a piece over the dual letter, the same holds for the readers
cut by a central element `c₀` passing the dual letters: the mate of `c₀ Θ` is `Θ^∨ c₀ = c₀ Θ^∨`
(`mateLetter_ocut`, `ocut_eq_rcut_of_letterCentralOn`), so the cut reader of the dual piece is the mate of the cut
reader (`RecordDatum.mate_cutReaders_of_mates`), and so at every cut (`RecordDatum.exists_mate_cutReaders_of_mates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum.WholeLifts (cutReaders)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {ls : Set (Fin R.letters)} {c₀ : R.Reg → L.K}

/-- **The cut reader of a dual piece is the mate of the cut reader** (Section 15): when the reader of the
piece `a'` over the dual letter is the mate of the reader of `a`, and `c₀` is central and passes the dual letter, the
mate of `c₀ Θ_a` is `Θ_a^∨ c₀ = c₀ Θ_a^∨ = c₀ Θ_(a')`. -/
theorem mate_cutReaders_of_mates (hc₀ : R.LetterCentralOn laws ls c₀) (hrd : ∀ a, R.OBimod laws (rd a))
    {a a' : Fin p} (hb : base a' = R.dual (base a)) (hls : R.dual (base a) ∈ ls)
    (h : rd a' = ocast R (congrArg (fun x => [x]) hb).symm (congrArg (fun x => [x]) hb).symm
      (mateLetter laws (base a) (rd a))) :
    cutReaders R c₀ rd a' = ocast R (congrArg (fun x => [x]) hb).symm (congrArg (fun x => [x]) hb).symm
      (mateLetter laws (base a) (cutReaders R c₀ rd a)) := by
  show ocut R c₀ (rd a') = ocast R _ _ (mateLetter laws (base a) (ocut R c₀ (rd a)))
  rw [mateLetter_ocut hc₀.1 (hrd a),
    ← ocut_eq_rcut_of_letterCentralOn hc₀ (fun x hx => by rw [List.mem_singleton.mp hx]; exact hls) _
      (obimod_mateLetter (hrd a)), h, ocast_ocut_comm]

/-- **The mates of the cut readers are cut readers of dual pieces at every cut** (Section 15): when
the mate of the reader of every piece is the reader of a piece over the dual letter and `c₀` is central and passes the
dual letters of the pieces. -/
theorem exists_mate_cutReaders_of_mates (hc₀ : R.LetterCentralOn laws ls c₀) (hrd : ∀ a, R.OBimod laws (rd a))
    (hls : ∀ a, R.dual (base a) ∈ ls)
    (hm : ∀ a, ∃ (a' : Fin p) (hb : base a' = R.dual (base a)),
      rd a' = ocast R (congrArg (fun x => [x]) hb).symm (congrArg (fun x => [x]) hb).symm
        (mateLetter laws (base a) (rd a))) (k : R.Reg → L.K) (a : Fin p) :
    ∃ (a' : Fin p) (hb : base a' = R.dual (base a)),
      ocut R k (cutReaders R c₀ rd a') = ocut R k (ocast R (congrArg (fun x => [x]) hb).symm
        (congrArg (fun x => [x]) hb).symm (mateLetter laws (base a) (cutReaders R c₀ rd a))) := by
  obtain ⟨a', hb, h⟩ := hm a
  exact ⟨a', hb, by rw [mate_cutReaders_of_mates hc₀ hrd hb (hls a) h]⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
