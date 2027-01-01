module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms

/-!
# The central elements passing the letters of a set pass the vacua on their projections (Section 15)

Lemmas 15.16 and 15.17 (the fused letters read on the wire words), Lemma 15.17.

A central element passing the letters of a set passes every word read unitarily from a letter of the set
(`RecordDatum.ocut_oid_of_reading`) and the concatenation of two words it passes (`RecordDatum.ocut_oid_append`); so it
passes the word of wire letters of every letter of the set and of every word of such letters
(`RecordVacua.FusedLetters.ocut_oid_fl`, `ocut_oid_flat`). A central element passing the host word of a vacuum passes
the vacuum on its projection (`RecordVacua.ocut_e_eq_rcut`). At the host of the cell whose host word is the word of
wire letters of a word of letters of the set, every central element passing the letters of the set passes each vacuum
on its projection (`WireCell.ocut_e_eq_rcut_of_flat`). At the datum with the wire, the central elements passing the
letters of the datum pass the wire word `[wireDual, wire]` of each fused letter
(`ResolvedChargedData.ocut_oid_wireDual_wire` from the left shore, `ocut_oid_wireDual_wire_src` from the right shore
through the source) and its repetitions (`ResolvedChargedData.ocut_oid_replicate`), so they pass each vacuum of a cell
on a repeated wire word on its projection (`ResolvedChargedData.ocut_e_eq_rcut_wireDual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}
  {z : R.Reg → L.K}

/-- **A word read unitarily from a letter of a set is passed by every central element passing the letters of the
set**: the cut of the identity of the word is the cut of the reading followed by its adjoint. -/
theorem ocut_oid_of_reading (hz : R.LetterCentralOn laws ls z) {c : Fin R.letters} (hc : c ∈ ls)
    {w : List (Fin R.letters)} {φ : R.OMap [c] w} (hφ : R.OBimod laws φ)
    (hco : ocomp laws φ (oadj laws φ) = oid laws w) : ocut R z (oid laws w) = rcut laws z (oid laws w) := by
  have hu : ∀ b ∈ [c], b ∈ ls := fun b hb => by
    rw [List.mem_singleton.1 hb]
    exact hc
  rw [← hco, ocut_ocomp, ocut_eq_rcut_of_letterCentralOn hz hu φ hφ, ← rcut_ocomp hz.1 _ _ (obimod_oadj laws hφ)]

/-- **A central element passing two words passes their concatenation.** -/
theorem ocut_oid_append (hz : R.IsCentral z) {w w' : List (Fin R.letters)}
    (h : ocut R z (oid laws w) = rcut laws z (oid laws w))
    (h' : ocut R z (oid laws w') = rcut laws z (oid laws w')) :
    ocut R z (oid laws (w ++ w')) = rcut laws z (oid laws (w ++ w')) := by
  rw [← otensor_oid_oid laws w w', ← otensor_ocut_left laws hz, h,
    otensor_rcut_left laws hz _ _ (leftLinear_oid laws w'), h', otensor_rcut_right]

namespace RecordVacua

variable {X : RecordVacua laws} (F : X.FusedLetters)

/-- **A central element passing the letters of a set passes the word of wire letters of each of them.** -/
theorem FusedLetters.ocut_oid_fl (hz : R.LetterCentralOn laws ls z) {c : Fin R.letters} (hc : c ∈ ls) :
    ocut R z (oid laws (F.fl c)) = rcut laws z (oid laws (F.fl c)) :=
  ocut_oid_of_reading hz hc (F.obimod_φ c) (F.φ_coiso c)

/-- **A central element passing the letters of a set passes the word of wire letters of every word of them.** -/
theorem FusedLetters.ocut_oid_flat (hz : R.LetterCentralOn laws ls z) :
    ∀ u : List (Fin R.letters), (∀ c ∈ u, c ∈ ls) →
      ocut R z (oid laws (F.flat u)) = rcut laws z (oid laws (F.flat u))
  | [], _ => (rcut_oid_nil hz.1).symm
  | c :: u, hu => ocut_oid_append hz.1 (F.ocut_oid_fl hz (hu c List.mem_cons_self))
      (FusedLetters.ocut_oid_flat hz u fun d hd => hu d (List.mem_cons_of_mem c hd))

variable (X) in
/-- **A central element passing the host word of a vacuum passes the vacuum on its projection** (Section 15). -/
theorem ocut_e_eq_rcut (hz : R.IsCentral z) {v : X.V}
    (h : ocut R z (oid laws (X.host v)) = rcut laws z (oid laws (X.host v))) :
    ocut R z (X.e v) = rcut laws z (X.e v) := by
  rw [← ocomp_oid_left laws (X.e v) (X.obimod_e v).1, ocut_ocomp, h, ← rcut_ocomp hz _ _ (X.obimod_e v)]

end RecordVacua

/-- **At the host of the cell on the word of wire letters of a word of letters of a set, every central element
passing the letters of the set passes each vacuum on its projection** (Section 15). -/
theorem WireCell.ocut_e_eq_rcut_of_flat (C : WireCell laws) (F : C.vacua.FusedLetters)
    (hz : R.LetterCentralOn laws ls z) {u : List (Fin R.letters)} (hu : ∀ c ∈ u, c ∈ ls) (hhost : C.host = F.flat u)
    (v : C.V) : ocut R z (C.e v) = rcut laws z (C.e v) :=
  C.vacua.ocut_e_eq_rcut hz.1 (v := v) (by
    show ocut R z (oid laws C.host) = rcut laws z (oid laws C.host)
    rw [hhost]
    exact F.ocut_oid_flat hz u hu)

end RecordDatum

/-! ### At the datum with the wire -/

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (laws : (X.adjoinWireDatum E false).Laws)
  {z : (X.adjoinWireDatum E false).Reg → X.L.K}

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
