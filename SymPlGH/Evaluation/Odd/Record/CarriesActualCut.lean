module

public import SymPlGH.Evaluation.Odd.Record.ActualCut
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReach

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers and charts cut by a scalar carry the actual neutral diagrams

Section 13 and Lemmas 15.17 and 15.23.

Actual readers and charts carry the actual neutral diagrams (`WholeLifts.Actual.carriesActual`): the transports of
actual neutral diagrams are cuts of the transports of physical maps, and the bent densities of the reader states of
physical states are bends of physical maps.

Let `c` be a self-adjoint idempotent scalar passing the readers of the pieces, and cut actual readers and charts by
`c`. A live reader cut by `c` at an atom `e` forces `e ≤ c`
(`prod_eq_of_reach_cutReaders`), so a nonempty path at the cut readers starts and ends below `c`, where the transports
at the cut readers are those of actual diagrams (`transportPath_mem_actDiag_cut`). The density of a reader state at
the cut readers agrees after the cut by `c` with the density at the uncut readers
(`ocut_density_readerWord_cutReaders`), so below `c` its cut bent density is the cut bent density of a physical map
(`ocut_bend_cutBy_eq`); at an atom off `c` the cut readers of a nonempty word vanish and so does the cut bent density.
So the cut readers and charts carry the actual neutral diagrams when the middle cut fixes the cut charts
(`WholeLifts.carriesActual_of_cutPass`); for a scalar central on the letters of the pieces this holds
(`WholeLifts.carriesActual_of_cut`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The density of a state read by self-adjoint readers** is the density of the state between the readers. -/
theorem density_ocomp_selfAdj {u v : List (Fin R.letters)} (Θ : R.OMap v v) (hs : oadj laws Θ = Θ)
    (w : R.OMap u v) :
    ocomp laws (ocomp laws Θ w) (oadj laws (ocomp laws Θ w)) =
      ocomp laws (ocomp laws Θ (ocomp laws w (oadj laws w))) Θ := by
  rw [oadj_ocomp, hs]
  simp only [ocomp_assoc]

/-- **The density of a state read by self-adjoint bimodule readers is a bimodule map** when the density of the state
is. -/
theorem obimod_density_ocomp_selfAdj {u v : List (Fin R.letters)} {Θ : R.OMap v v} (hΘ : R.OBimod laws Θ)
    (hs : oadj laws Θ = Θ) {w : R.OMap u v} (hD : R.OBimod laws (ocomp laws w (oadj laws w))) :
    R.OBimod laws (ocomp laws (ocomp laws Θ w) (oadj laws (ocomp laws Θ w))) := by
  rw [density_ocomp_selfAdj Θ hs w]
  exact obimod_ocomp (obimod_ocomp hΘ hD) hΘ

variable {ls : Set (Fin R.letters)} {c : R.Reg → L.K}

/-- **A reader cut by a self-adjoint idempotent scalar that is live at an atom puts the atom below it.** -/
theorem prod_eq_of_reach_cutReaders (hcS : W.Scalar c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    {rd : R.PieceReaders base} {a : Fin p} {e k : W.Atom} (h : W.reach (cutReaders R c rd) a e = some k) :
    R.prod e.1 c = e.1 := by
  rcases atom_prod_cases e hcS hcs hcc with he | he
  · exact he
  · exfalso
    apply (W.reach_some h).1
    show ocut R e.1 (ocut R c (rd a)) = 0
    rw [ocut_ocut laws, he, ocut_zero_left]

/-- **A nonempty path live at the readers cut by a self-adjoint idempotent scalar starts below it.** -/
theorem prod_eq_of_trm_cutReaders (hcS : W.Scalar c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    {rd : R.PieceReaders base} {a : Fin p} {Lw : List (Fin p)} {e k : W.Atom}
    (h : W.trm (cutReaders R c rd) e (a :: Lw) = some k) : R.prod e.1 c = e.1 := by
  rw [trm_cons] at h
  obtain ⟨k', hk', -⟩ := Option.bind_eq_some_iff.mp h
  exact prod_eq_of_reach_cutReaders hcS hcs hcc hk'

/-- The readers pass a central element passing their letters. -/
theorem ocut_eq_rcut_readers_of_central {rd : R.PieceReaders base} (hc : R.LetterCentralOn laws ls c)
    (hls : ∀ a, base a ∈ ls ∧ R.dual (base a) ∈ ls) (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocut R c (rd a) = rcut laws c (rd a) :=
  ocut_eq_rcut_of_letterCentralOn hc (fun b hb => by rw [List.mem_singleton.mp hb]; exact (hls a).1) _ (hrdb a)

/-- **The middle cut fixes a map cut by a central idempotent passing its letter**: `M_c (c x) = c x`. -/
theorem middleCut_ocut_of_letter (hc : R.IsCentral c) (hcc : R.prod c c = c) {b : Fin R.letters}
    (hb : ocut R c (oid laws [b]) = rcut laws c (oid laws [b])) {u : List (Fin R.letters)}
    (x : R.OMap u [b, R.dual b]) (hx : R.OBimod laws x) :
    ocomp laws (middleCut laws b c) (ocut R c x) = ocut R c x := by
  have e1 : otensor laws (oid laws [b]) (ocut R c (oid laws [R.dual b])) =
      ocut R c (otensor laws (oid laws [b]) (oid laws [R.dual b])) := by
    rw [← otensor_rcut_left laws hc _ _ (leftLinear_oid laws _), ← hb, otensor_ocut_left laws hc]
  have e2 : ocut R c (otensor laws (oid laws [b]) (oid laws [R.dual b])) = ocut R c (oid laws [b, R.dual b]) :=
    congrArg (ocut R c) (otensor_oid_oid laws [b] [R.dual b])
  unfold middleCut
  rw [e1, e2, ← ocut_ocomp, ocomp_oid_left laws _ (obimod_ocut hc hx).1, ocut_ocut laws, hcc]

variable {rd : R.PieceReaders base} (hc : R.IsCentral c) (hcR : ∀ a, ocut R c (rd a) = rcut laws c (rd a))
  (hcc : R.prod c c = c) (hcs : R.star c = c) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hrdadj : ∀ a, oadj laws (rd a) = rd a)

include hc hcR hcc hcs hrdb hrdadj in
/-- **The densities of the reader states at the readers cut by `c` agree after the cut by `c` with those at the
readers**, for a state whose density is a bimodule map: the cut moves through the density to the readers on either
side, where the cut readers agree with the readers after the cut (`ocut_readerWord_cutReaders_eq`). -/
theorem ocut_density_readerWord_cutReaders (U : List (Fin p)) {w : R.OMap [] (U.map base)}
    (hD : R.OBimod laws (ocomp laws w (oadj laws w))) :
    ocut R c (ocomp laws (ocomp laws (readerWord laws (cutReaders R c rd) U) w)
        (oadj laws (ocomp laws (readerWord laws (cutReaders R c rd) U) w))) =
      ocut R c (ocomp laws (ocomp laws (readerWord laws rd U) w)
        (oadj laws (ocomp laws (readerWord laws rd U) w))) := by
  have hrbc : ∀ a, R.OBimod laws (cutReaders R c rd a) := obimod_cutReaders hc hrdb
  have hrac : ∀ a, oadj laws (cutReaders R c rd a) = cutReaders R c rd a :=
    cutReaders_adj hc hrdb hcs hrdadj
  have hΘ := obimod_readerWord_of laws hrdb U
  have hkey := ocut_readerWord_cutReaders_eq (hc := hc) (hcR := hcR) (hcc := hcc) (hrdb := hrdb) U
  -- the density of a reader state is the density of the state between the readers
  rw [density_ocomp_selfAdj _ (oadj_readerWord_of hrbc hrac U), density_ocomp_selfAdj _
    (oadj_readerWord_of hrdb hrdadj U)]
  have hG : R.OBimod laws (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w))) := obimod_ocomp hΘ hD
  have hGc : ocut R c (ocomp laws (readerWord laws (cutReaders R c rd) U) (ocomp laws w (oadj laws w))) =
      ocut R c (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w))) := by
    rw [ocut_ocomp, hkey, ← ocut_ocomp]
  calc ocut R c (ocomp laws (ocomp laws (readerWord laws (cutReaders R c rd) U) (ocomp laws w (oadj laws w)))
          (readerWord laws (cutReaders R c rd) U))
      = ocomp laws (ocut R c (ocomp laws (readerWord laws (cutReaders R c rd) U) (ocomp laws w (oadj laws w))))
          (readerWord laws (cutReaders R c rd) U) := ocut_ocomp laws _ _ _
    _ = ocomp laws (ocut R c (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w))))
          (readerWord laws (cutReaders R c rd) U) := by rw [hGc]
    _ = ocut R c (ocomp laws (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w)))
          (readerWord laws (cutReaders R c rd) U)) := (ocut_ocomp laws _ _ _).symm
    _ = ocomp laws (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w)))
          (ocut R c (readerWord laws (cutReaders R c rd) U)) := (ocomp_ocut_right laws hc _ _ hG.1 hG.2.1).symm
    _ = ocomp laws (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w)))
          (ocut R c (readerWord laws rd U)) := by rw [hkey]
    _ = ocut R c (ocomp laws (ocomp laws (readerWord laws rd U) (ocomp laws w (oadj laws w)))
          (readerWord laws rd U)) := ocomp_ocut_right laws hc _ _ hG.1 hG.2.1

include hc hcR hcc hcs hrdb hrdadj in
/-- **The readers and charts cut by a scalar passing the readers carry the actual neutral diagrams**
(Section 13 and Lemma 15.17), when the uncut readers and charts are actual, the uncut readers self-adjoint bimodule
maps, the uncut charts bimodule maps and the cut charts fixed by the middle cut: the transports along a nonempty path
start and end below `c`, where they are cuts of transports of physical maps (`transportPath_mem_actDiag_cut`,
`transportPathInv_mem_actDiag_cut`); the cut bent density of a reader state is, below `c`, the cut bent density of the
reader state at the uncut readers and charts (`ocut_density_readerWord_cutReaders`, `ocut_bend_cutBy_eq`), and off
`c` it vanishes on a nonempty word. No letter needs to pass `c`. -/
theorem carriesActual_of_cutPass (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    (hch : ∀ a, R.OBimod laws (ChU.chart a))
    (hM : ∀ a, ocomp laws (middleCut laws (base a) c) (ocut R c (ChU.chart a)) = ocut R c (ChU.chart a))
    {Ch : W.LocalCharts (cutReaders R c rd)} (hcut : Ch = ChU.cutBy c) :
    W.CarriesActual CL X Ch := by
  subst hcut
  have hpass := hcR
  have hpassC : ∀ a, ocut R c (cutReaders R c rd a) = rcut laws c (cutReaders R c rd a) := fun a => by
    show ocut R c (ocut R c (rd a)) = rcut laws c (ocut R c (rd a))
    rw [rcut_ocut laws hc, ← hpass a, ocut_ocut laws, hcc]
  refine ⟨fun hW _ _ Lw {e k} hek {U U'} {f} hf hneu => ?_, fun hW _ _ Lw {e k} hek {U U'} {g} hg hneu => ?_,
    fun hW hC _ _ U {w} hw hB e => ?_, ⟨rd, ChU, hA⟩⟩
  · cases Lw with
    | nil =>
      obtain rfl : e = k := Option.some.inj hek
      exact hf
    | cons a Lw =>
      exact transportPath_mem_actDiag_cut (hc := hc) (hcR := hcR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
        (hW := hW) hcS (ChU.cutBy c) ChU (fun _ => rfl) hA hrdadj (a :: Lw) hek
        (prod_eq_of_trm_cutReaders hcS hcs hcc hek) hf hneu
  · cases Lw with
    | nil =>
      obtain rfl : e = k := Option.some.inj hek
      exact hg
    | cons a Lw =>
      exact transportPathInv_mem_actDiag_cut (hc := hc) (hcR := hcR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
        (hW := hW) hcS (ChU.cutBy c) ChU (fun _ => rfl) hA hrdadj (a :: Lw) hek
        (trm_le_of_passes hcS hcs hcc hpassC hek (prod_eq_of_trm_cutReaders hcS hcs hcc hek)) hg hneu
  · -- the uncut reader state and its density
    have hΘ := obimod_readerWord_of laws hrdb U
    have hv : OPinAdj CL X (ocomp laws (readerWord laws rd U) w) :=
      (opinAdj_readerWord hrdb (fun a => opinAdj_reader hA hrdadj a) U).ocomp hw
    have hvB := obimod_density_ocomp_selfAdj hΘ (oadj_readerWord_of hrdb hrdadj U) hB
    have hphys := opinHolds_bend_of hW hA hch U (hv.ocomp (hv.oadj (R.leftLinear_compNode laws hΘ.1 _))) hvB
    rcases atom_prod_cases e hcS hcs hcc with he | he
    · exact ⟨_, hphys.1, hphys.2, ocut_bend_cutBy_eq hc hcc hcs hW ChU hch hM U
        (ocut_density_readerWord_cutReaders hc hcR hcc hcs hrdb hrdadj U hB) e he⟩
    · cases U with
      | nil => exact ⟨_, hphys.1, hphys.2, rfl⟩
      | cons a U =>
        have h0 : ocut R e.1 (readerWord laws (cutReaders R c rd) (a :: U)) = 0 := by
          rw [readerWord_cutReaders_cons hc hcc hrdb hpass a U, ocut_ocut laws, he, ocut_zero_left]
        refine ⟨0, opinHolds_zero, obimod_zero, ?_⟩
        rw [← bend_ocut hW hC _ e.2.1.1, ocut_ocomp, ocut_ocomp, h0, ocomp_zero_left, ocomp_zero_left]
        exact (bend_zero (W := W) (Ch := ChU.cutBy c) (a :: U)).trans (ocut_zero _).symm


/-- **The readers and charts cut by a scalar passing their letters carry the actual neutral diagrams**
(Section 13 and Lemma 15.17): the scalar passes the readers (`ocut_eq_rcut_readers_of_central`) and the middle cut
fixes the cut charts (`middleCut_ocut_of_letter`), so `carriesActual_of_cutPass` applies. -/
theorem carriesActual_of_cut {rd : R.PieceReaders base} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (hcs : R.star c = c) (hls : ∀ a, base a ∈ ls ∧ R.dual (base a) ∈ ls) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hcS : W.Scalar c) {ChU : W.LocalCharts rd} (hA : W.Actual CL X ChU)
    (hch : ∀ a, R.OBimod laws (ChU.chart a)) {Ch : W.LocalCharts (cutReaders R c rd)} (hcut : Ch = ChU.cutBy c) :
    W.CarriesActual CL X Ch :=
  carriesActual_of_cutPass hc.1 (ocut_eq_rcut_readers_of_central hc hls hrdb) hcc hcs hrdb hrdadj hcS hA hch
    (fun a => middleCut_ocut_of_letter hc.1 hcc (hc.2 _ (hls a).1) _ (hch a)) hcut

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
